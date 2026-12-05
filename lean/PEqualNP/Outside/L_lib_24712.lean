import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24712

open PEqualNP.UniformTemplate

theorem heck_yeah : True := trivial

lemma testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    have hm : maskOf (N + 1) p = if p N then maskOf N p ||| (1 <<< N) else maskOf N p := by
      simp [maskOf, List.range_succ, List.foldl_append]
    rw [hm]
    rcases lt_trichotomy t N with h | rfl | h
    · split_ifs <;> simp [Nat.testBit_or, ih, Nat.one_shiftLeft, h, h.ne',
        show t < N + 1 by omega]
    · split_ifs with hp <;> simp [Nat.testBit_or, ih, Nat.one_shiftLeft, hp]
    · split_ifs <;> simp [Nat.testBit_or, ih, Nat.one_shiftLeft,
        show ¬ t < N by omega, show N ≠ t by omega] <;> intro h' <;> exact absurd h' (by omega)

lemma maskOf_and (N : ℕ) (p q : ℕ → Bool) :
    maskOf N p &&& maskOf N q = maskOf N (fun t => p t && q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

lemma maskOf_or (N : ℕ) (p q : ℕ → Bool) :
    maskOf N p ||| maskOf N q = maskOf N (fun t => p t || q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_or, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

lemma getRel_snoc_last (c : List ℕ) (x : ℕ) : getRel (c ++ [x]) (c.length + 1) = x := by
  simp [getRel]

lemma getRel_snoc_at (c : List ℕ) (x j : ℕ) (h : j = c.length + 1) : getRel (c ++ [x]) j = x := by
  subst h; exact getRel_snoc_last c x

lemma getRel_snoc_old (c : List ℕ) (x j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ c.length) :
    getRel (c ++ [x]) j = getRel c j := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]

def val (n : ℕ) (g : ℕ → ℕ) (s k : ℕ) : ℕ := (List.range' s k).foldl (fun acc j => acc * n + g j) 0

lemma foldl_shift (n : ℕ) (g : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    l.foldl (fun acc j => acc * n + g j) a = a * n ^ l.length + l.foldl (fun acc j => acc * n + g j) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (0 * n + g x)]
    ring

lemma val_succ (n : ℕ) (g : ℕ → ℕ) (s k : ℕ) : val n g s (k + 1) = g s * n ^ k + val n g (s + 1) k := by
  unfold val
  rw [List.range'_succ, List.foldl_cons, foldl_shift, List.length_range']
  ring

lemma val_lt (n : ℕ) (g : ℕ → ℕ) (hg : ∀ j, g j < n) (s k : ℕ) : val n g s k < n ^ k := by
  induction k generalizing s with
  | zero => simp [val]
  | succ k ih =>
    rw [val_succ, pow_succ]
    have h1 := ih (s + 1)
    have h2 : g s + 1 ≤ n := hg s
    have h3 : (g s + 1) * n ^ k ≤ n * n ^ k := Nat.mul_le_mul_right _ h2
    nlinarith

lemma decomp (n P t : ℕ) : t = t / (P * n) * (P * n) + t / P % n * P + t % P := by
  have h1 := Nat.div_add_mod t P
  have h2 := Nat.div_add_mod (t / P) n
  rw [Nat.div_div_eq_div_mul] at h2
  conv_lhs => rw [← h1, ← h2]
  ring

lemma dig_split (n H w lo a b : ℕ) (hn : 1 ≤ n) (hw : w < n) (hlo : lo < n ^ (a - 1)) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    dig n (H * (n ^ (a - 1) * n) + w * n ^ (a - 1) + lo) b =
      if b = a then w else if b < a then lo / n ^ (b - 1) % n else H / n ^ (b - 1 - a) % n := by
  have hP : 0 < n ^ (a - 1) := by positivity
  unfold dig
  split_ifs with h1 h2
  · subst h1
    rw [show H * (n ^ (b - 1) * n) + w * n ^ (b - 1) + lo = lo + (H * n + w) * n ^ (b - 1) by ring,
      Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hlo, zero_add,
      show H * n + w = w + n * H by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw]
  · have hQ : 0 < n ^ (b - 1) := by positivity
    have hpow : n ^ (a - 1) = n ^ (b - 1) * (n * n ^ (a - b - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [hpow, show H * (n ^ (b - 1) * (n * n ^ (a - b - 1)) * n) + w * (n ^ (b - 1) * (n * n ^ (a - b - 1))) + lo
        = lo + n * (H * n ^ (a - b - 1) * n + w * n ^ (a - b - 1)) * n ^ (b - 1) by ring,
      Nat.add_mul_div_right _ _ hQ, Nat.add_mul_mod_self_left]
  · have hba : a < b := by omega
    have hpow : n ^ (b - 1) = n ^ (a - 1) * n * n ^ (b - 1 - a) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    have hlt : w * n ^ (a - 1) + lo < n ^ (a - 1) * n := by
      have : (w + 1) * n ^ (a - 1) ≤ n * n ^ (a - 1) := Nat.mul_le_mul_right _ hw
      nlinarith
    rw [hpow, ← Nat.div_div_eq_div_mul,
      show H * (n ^ (a - 1) * n) + w * n ^ (a - 1) + lo = (w * n ^ (a - 1) + lo) + H * (n ^ (a - 1) * n) by ring,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]

lemma setDig_spec (n r t a v : ℕ) (hn : 1 ≤ n) (ha1 : 1 ≤ a) (har : a ≤ r) (ht : t < n ^ r) (hv : v < n) :
    setDig n t a v < n ^ r ∧ dig n (setDig n t a v) a = v ∧
      ∀ b, 1 ≤ b → b ≠ a → dig n (setDig n t a v) b = dig n t b := by
  set P := n ^ (a - 1) with hPdef
  have hP : 0 < P := by positivity
  have hd := decomp n P t
  set H := t / (P * n)
  set x := t / P % n
  set lo := t % P
  have hx : x < n := Nat.mod_lt _ (by omega)
  have hlo : lo < P := Nat.mod_lt _ hP
  have hdig : dig n t a = x := rfl
  have hset : setDig n t a v = H * (P * n) + v * P + lo := by
    unfold setDig; rw [hdig, ← hPdef]; omega
  have hpr : n ^ r = P * n * n ^ (r - a) := by
    rw [hPdef, ← pow_succ, ← pow_add]; congr 1; omega
  refine ⟨?_, ?_, ?_⟩
  · have hH : H < n ^ (r - a) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc t < n ^ r := ht
        _ = n ^ (r - a) * (P * n) := by rw [hpr]; ring
    have h1 : v * P + lo < P * n := by
      have : (v + 1) * P ≤ n * P := Nat.mul_le_mul_right _ hv
      nlinarith
    have h2 : (H + 1) * (P * n) ≤ n ^ (r - a) * (P * n) := Nat.mul_le_mul_right _ hH
    rw [hset, hpr]
    nlinarith
  · rw [hset, dig_split n H v lo a a hn hv hlo ha1 ha1]; simp
  · intro b hb hba
    rw [hset, dig_split n H v lo a b hn hv hlo ha1 hb]
    conv_rhs => rw [hd, dig_split n H x lo a b hn hx hlo ha1 hb]
    simp [hba]

lemma iter_eq_round (n r m : ℕ) (K : List Rule) :
    ∀ k s, ∃ prv, iter n r m K (k + 1) s = round n r m K prv := by
  intro k
  induction k with
  | zero => intro s; exact ⟨s, rfl⟩
  | succ k ih => intro s; exact ih (round n r m K s)

lemma maskOf_not (N : ℕ) (p : ℕ → Bool) : (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_maskOf, testBit_maskOf]
  cases decide (t < N) <;> cases p t <;> rfl

lemma maskOf_ext (N : ℕ) (p q : ℕ → Bool) (h : ∀ t < N, p t = q t) : maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_maskOf, testBit_maskOf]
  by_cases ht : t < N
  · rw [h t ht]
  · simp [ht]

def F (n r m : ℕ) (prv c : List ℕ) (X : List Rule) : List ℕ :=
  X.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) c

lemma F_append (n r m : ℕ) (prv c : List ℕ) (X Y : List Rule) :
    F n r m prv c (X ++ Y) = F n r m prv (F n r m prv c X) Y := by
  simp [F, List.foldl_append]

lemma F_length (n r m : ℕ) (prv : List ℕ) (X : List Rule) :
    ∀ c : List ℕ, (F n r m prv c X).length = c.length + X.length := by
  induction X with
  | nil => intro c; simp [F]
  | cons x xs ih =>
    intro c
    show (F n r m prv (c ++ [evalRule n r m prv c x]) xs).length = _
    rw [ih]; simp; omega

lemma F_old (n r m : ℕ) (prv : List ℕ) (X : List Rule) :
    ∀ (c : List ℕ) (j : ℕ), 1 ≤ j → j ≤ c.length → getRel (F n r m prv c X) j = getRel c j := by
  induction X with
  | nil => intro c j _ _; rfl
  | cons x xs ih =>
    intro c j h1 h2
    show getRel (F n r m prv (c ++ [evalRule n r m prv c x]) xs) j = _
    rw [ih _ j h1 (by simp; omega), getRel_snoc_old _ _ _ h1 h2]

lemma any_maskOf (n r Z : ℕ) (g : ℕ → Bool) (t : ℕ) (hn : 1 ≤ n) (hZ1 : 1 ≤ Z) (hZr : Z ≤ r)
    (ht : t < n ^ r) :
    ((List.range n).any fun v => (maskOf (n ^ r) g).testBit (setDig n t Z v)) =
      ((List.range n).any fun v => g (setDig n t Z v)) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨v, hv, h⟩
    have hv' := List.mem_range.mp hv
    simp [testBit_maskOf, (setDig_spec n r t Z v hn hZ1 hZr ht hv').1] at h
    exact ⟨v, hv, h⟩
  · rintro ⟨v, hv, h⟩
    have hv' := List.mem_range.mp hv
    refine ⟨v, hv, ?_⟩
    simp [testBit_maskOf, (setDig_spec n r t Z v hn hZ1 hZr ht hv').1, h]

def stepB (p q Z l : ℕ) : List Rule :=
  [.lt q p, .lt q Z, .lt Z p, .and (l + 2) (l + 3), .ex Z (l + 4), .not (l + 5), .and (l + 1) (l + 6)]

def mzB (p q Z l : ℕ) : List Rule :=
  [.lt Z p, .lt q Z, .or (l + 1) (l + 2), .ex Z (l + 3), .not (l + 4)]

lemma stepB_sem (n r m : ℕ) (prv c : List ℕ) (l p q Z : ℕ) (hl : c.length = l)
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hq : 1 ≤ q) (hZ1 : 1 ≤ Z) (hZr : Z ≤ r) (hpZ : p ≠ Z) (hqZ : q ≠ Z) :
    (F n r m prv c (stepB p q Z l)).length = l + 7 ∧
    getRel (F n r m prv c (stepB p q Z l)) (l + 7) =
      maskOf (n ^ r) (fun t => decide (dig n t p = dig n t q + 1)) := by
  refine ⟨by rw [F_length, hl]; rfl, ?_⟩
  simp only [stepB, F, List.foldl_cons, List.foldl_nil]
  set e1 := evalRule n r m prv c (.lt q p) with he1
  set c1 := c ++ [e1] with hc1
  set e2 := evalRule n r m prv c1 (.lt q Z) with he2
  set c2 := c1 ++ [e2] with hc2
  set e3 := evalRule n r m prv c2 (.lt Z p) with he3
  set c3 := c2 ++ [e3] with hc3
  set e4 := evalRule n r m prv c3 (.and (l + 2) (l + 3)) with he4
  set c4 := c3 ++ [e4] with hc4
  set e5 := evalRule n r m prv c4 (.ex Z (l + 4)) with he5
  set c5 := c4 ++ [e5] with hc5
  set e6 := evalRule n r m prv c5 (.not (l + 5)) with he6
  set c6 := c5 ++ [e6] with hc6
  set e7 := evalRule n r m prv c6 (.and (l + 1) (l + 6)) with he7
  have L1 : c1.length = l + 1 := by simp [c1, hl]
  have L2 : c2.length = l + 2 := by simp [c2, L1]
  have L3 : c3.length = l + 3 := by simp [c3, L2]
  have L4 : c4.length = l + 4 := by simp [c4, L3]
  have L5 : c5.length = l + 5 := by simp [c5, L4]
  have L6 : c6.length = l + 6 := by simp [c6, L5]
  have g7 : getRel (c6 ++ [e7]) (l + 7) = e7 := getRel_snoc_at _ _ _ (by omega)
  have g61 : getRel c6 (l + 1) = e1 := by
    show getRel (c5 ++ [e6]) (l + 1) = e1
    rw [getRel_snoc_old _ _ _ (by omega) (by omega)]
    show getRel (c4 ++ [e5]) (l + 1) = e1
    rw [getRel_snoc_old _ _ _ (by omega) (by omega)]
    show getRel (c3 ++ [e4]) (l + 1) = e1
    rw [getRel_snoc_old _ _ _ (by omega) (by omega)]
    show getRel (c2 ++ [e3]) (l + 1) = e1
    rw [getRel_snoc_old _ _ _ (by omega) (by omega)]
    show getRel (c1 ++ [e2]) (l + 1) = e1
    rw [getRel_snoc_old _ _ _ (by omega) (by omega)]
    show getRel (c ++ [e1]) (l + 1) = e1
    exact getRel_snoc_at _ _ _ (by omega)
  have g66 : getRel c6 (l + 6) = e6 := by
    show getRel (c5 ++ [e6]) (l + 6) = e6
    exact getRel_snoc_at _ _ _ (by omega)
  have g55 : getRel c5 (l + 5) = e5 := by
    show getRel (c4 ++ [e5]) (l + 5) = e5
    exact getRel_snoc_at _ _ _ (by omega)
  have g44 : getRel c4 (l + 4) = e4 := by
    show getRel (c3 ++ [e4]) (l + 4) = e4
    exact getRel_snoc_at _ _ _ (by omega)
  have g32 : getRel c3 (l + 2) = e2 := by
    show getRel (c2 ++ [e3]) (l + 2) = e2
    rw [getRel_snoc_old _ _ _ (by omega) (by omega)]
    show getRel (c1 ++ [e2]) (l + 2) = e2
    exact getRel_snoc_at _ _ _ (by omega)
  have g33 : getRel c3 (l + 3) = e3 := by
    show getRel (c2 ++ [e3]) (l + 3) = e3
    exact getRel_snoc_at _ _ _ (by omega)
  show getRel (c6 ++ [e7]) (l + 7) = _
  rw [g7, he7]
  simp only [evalRule]
  rw [g61, g66, he6]
  simp only [evalRule]
  rw [g55, he5]
  simp only [evalRule]
  rw [g44, he4]
  simp only [evalRule]
  rw [g32, g33, he3, he2, he1]
  simp only [evalRule]
  simp only [maskOf_and, maskOf_not]
  apply maskOf_ext
  intro t ht
  rw [any_maskOf n r Z _ t hn hZ1 hZr ht]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false, List.mem_range]
  have hX : ∀ v, v < n → dig n (setDig n t Z v) Z = v ∧ dig n (setDig n t Z v) p = dig n t p ∧
      dig n (setDig n t Z v) q = dig n t q := fun v hv =>
    ⟨(setDig_spec n r t Z v hn hZ1 hZr ht hv).2.1, (setDig_spec n r t Z v hn hZ1 hZr ht hv).2.2 p hp hpZ,
      (setDig_spec n r t Z v hn hZ1 hZr ht hv).2.2 q hq hqZ⟩
  have hpn : dig n t p < n := Nat.mod_lt _ (by omega)
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    have hv : dig n t q + 1 < n := by omega
    have := h2 (dig n t q + 1) hv
    obtain ⟨a1, a2, a3⟩ := hX _ hv
    rw [a1, a2, a3] at this
    omega
  · intro h
    refine ⟨by omega, fun v hv hg => ?_⟩
    obtain ⟨a1, a2, a3⟩ := hX v hv
    rw [a1, a2, a3] at hg
    omega

lemma mzB_sem (n r m : ℕ) (prv c : List ℕ) (l p q Z : ℕ) (hl : c.length = l)
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hq : 1 ≤ q) (hZ1 : 1 ≤ Z) (hZr : Z ≤ r) (hpZ : p ≠ Z) (hqZ : q ≠ Z) :
    (F n r m prv c (mzB p q Z l)).length = l + 5 ∧
    getRel (F n r m prv c (mzB p q Z l)) (l + 5) =
      maskOf (n ^ r) (fun t => decide (dig n t p = 0 ∧ dig n t q = n - 1)) := by
  refine ⟨by rw [F_length, hl]; rfl, ?_⟩
  simp only [mzB, F, List.foldl_cons, List.foldl_nil]
  set e1 := evalRule n r m prv c (.lt Z p) with he1
  set c1 := c ++ [e1] with hc1
  set e2 := evalRule n r m prv c1 (.lt q Z) with he2
  set c2 := c1 ++ [e2] with hc2
  set e3 := evalRule n r m prv c2 (.or (l + 1) (l + 2)) with he3
  set c3 := c2 ++ [e3] with hc3
  set e4 := evalRule n r m prv c3 (.ex Z (l + 3)) with he4
  set c4 := c3 ++ [e4] with hc4
  set e5 := evalRule n r m prv c4 (.not (l + 4)) with he5
  have L1 : c1.length = l + 1 := by simp [c1, hl]
  have L2 : c2.length = l + 2 := by simp [c2, L1]
  have L3 : c3.length = l + 3 := by simp [c3, L2]
  have L4 : c4.length = l + 4 := by simp [c4, L3]
  have g5 : getRel (c4 ++ [e5]) (l + 5) = e5 := getRel_snoc_at _ _ _ (by omega)
  have g44 : getRel c4 (l + 4) = e4 := by
    show getRel (c3 ++ [e4]) (l + 4) = e4
    exact getRel_snoc_at _ _ _ (by omega)
  have g33 : getRel c3 (l + 3) = e3 := by
    show getRel (c2 ++ [e3]) (l + 3) = e3
    exact getRel_snoc_at _ _ _ (by omega)
  have g21 : getRel c2 (l + 1) = e1 := by
    show getRel (c1 ++ [e2]) (l + 1) = e1
    rw [getRel_snoc_old _ _ _ (by omega) (by omega)]
    show getRel (c ++ [e1]) (l + 1) = e1
    exact getRel_snoc_at _ _ _ (by omega)
  have g22 : getRel c2 (l + 2) = e2 := by
    show getRel (c1 ++ [e2]) (l + 2) = e2
    exact getRel_snoc_at _ _ _ (by omega)
  show getRel (c4 ++ [e5]) (l + 5) = _
  rw [g5, he5]
  simp only [evalRule]
  rw [g44, he4]
  simp only [evalRule]
  rw [g33, he3]
  simp only [evalRule]
  rw [g21, g22, he2, he1]
  simp only [evalRule]
  simp only [maskOf_or, maskOf_not]
  apply maskOf_ext
  intro t ht
  rw [any_maskOf n r Z _ t hn hZ1 hZr ht]
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  have hX : ∀ v, v < n → dig n (setDig n t Z v) Z = v ∧ dig n (setDig n t Z v) p = dig n t p ∧
      dig n (setDig n t Z v) q = dig n t q := fun v hv =>
    ⟨(setDig_spec n r t Z v hn hZ1 hZr ht hv).2.1, (setDig_spec n r t Z v hn hZ1 hZr ht hv).2.2 p hp hpZ,
      (setDig_spec n r t Z v hn hZ1 hZr ht hv).2.2 q hq hqZ⟩
  have hqn : dig n t q < n := Nat.mod_lt _ (by omega)
  constructor
  · intro h
    have h0 := h 0 (by omega)
    have hm := h (n - 1) (by omega)
    obtain ⟨a1, a2, a3⟩ := hX 0 (by omega)
    obtain ⟨b1, b2, b3⟩ := hX (n - 1) (by omega)
    rw [a1, a2, a3] at h0
    rw [b1, b2, b3] at hm
    omega
  · rintro ⟨h1, h2⟩ v hv hg
    obtain ⟨a1, a2, a3⟩ := hX v hv
    rw [a1, a2, a3] at hg
    omega

lemma wf_stepB (r D p q Z l : ℕ) (hp : 1 ≤ p ∧ p ≤ r) (hq : 1 ≤ q ∧ q ≤ r) (hZ : 1 ≤ Z ∧ Z ≤ r) :
    wfAux r D true l (stepB p q Z l) = true := by
  simp [stepB, wfAux]
  omega

lemma wf_mzB (r D p q Z l : ℕ) (hp : 1 ≤ p ∧ p ≤ r) (hq : 1 ≤ q ∧ q ≤ r) (hZ : 1 ≤ Z ∧ Z ≤ r) :
    wfAux r D true l (mzB p q Z l) = true := by
  simp [mzB, wfAux]
  omega

lemma succ_split (N a b x y : ℕ) (hx : x < N) (hy : y < N) :
    b * N + y = a * N + x + 1 ↔ (b = a ∧ y = x + 1) ∨ (b = a + 1 ∧ x + 1 = N ∧ y = 0) := by
  constructor
  · intro h
    rcases lt_trichotomy b a with hba | rfl | hab
    · exfalso
      have : (b + 1) * N ≤ a * N := Nat.mul_le_mul_right _ hba
      nlinarith
    · left; omega
    · right
      obtain ⟨e, rfl⟩ : ∃ e, b = a + 1 + e := ⟨b - (a + 1), by omega⟩
      rw [show (a + 1 + e) * N = a * N + N + e * N by ring] at h
      have he : e * N = 0 := by omega
      have he0 : e = 0 := by
        rcases Nat.mul_eq_zero.mp he with h0 | h0
        · exact h0
        · omega
      subst he0
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, hxN, rfl⟩)
    · ring
    · rw [show (a + 1) * N = a * N + N by ring]; omega

lemma max_split (N n a x : ℕ) (hx : x < N) (ha : a < n) :
    a * N + x + 1 = n * N ↔ a = n - 1 ∧ x + 1 = N := by
  obtain ⟨e, rfl⟩ : ∃ e, n = a + 1 + e := ⟨n - (a + 1), by omega⟩
  rw [show (a + 1 + e) * N = a * N + N + e * N by ring]
  constructor
  · intro h
    have he : e * N = 0 := by omega
    have he0 : e = 0 := by
      rcases Nat.mul_eq_zero.mp he with h0 | h0
      · exact h0
      · omega
    subst he0
    omega
  · rintro ⟨h1, h2⟩
    have he0 : e = 0 := by omega
    subst he0
    omega

lemma zero_split (N b y : ℕ) (hN : 0 < N) : b * N + y = 0 ↔ b = 0 ∧ y = 0 := by
  constructor
  · intro h
    have h1 : b * N = 0 := by omega
    rcases Nat.mul_eq_zero.mp h1 with h0 | h0
    · exact ⟨h0, by omega⟩
    · omega
  · rintro ⟨rfl, rfl⟩; simp

def dA (n t j : ℕ) : ℕ := n - 1 - dig n t (j + 1)
def dB (d n t j : ℕ) : ℕ := n - 1 - dig n t (d + j + 1)

def Ss (d n k t : ℕ) : Bool :=
  decide (val n (dB d n t) (d - (k + 1)) (k + 1) = val n (dA n t) (d - (k + 1)) (k + 1) + 1)

def Ms (d n k t : ℕ) : Bool :=
  decide (val n (dA n t) (d - (k + 1)) (k + 1) + 1 = n ^ (k + 1) ∧ val n (dB d n t) (d - (k + 1)) (k + 1) = 0)

def Zv (d : ℕ) : ℕ := d + d + 1

def mI : ℕ → ℕ
  | 0 => 5
  | k + 1 => 17 * k + 28

def lvl (d : ℕ) : ℕ → List Rule
  | 0 => mzB d (d + d) (Zv d) 0 ++ stepB d (d + d) (Zv d) 5
  | k + 1 => lvl d k ++ stepB (d - (k + 1)) (d + (d - (k + 1))) (Zv d) (lvl d k).length ++
      mzB (d - (k + 1)) (d + (d - (k + 1))) (Zv d) ((lvl d k).length + 7) ++
      [.eq (d - (k + 1)) (d + (d - (k + 1))), .and ((lvl d k).length + 13) (lvl d k).length,
       .and ((lvl d k).length + 7) (mI k), .and ((lvl d k).length + 12) (mI k),
       .or ((lvl d k).length + 14) ((lvl d k).length + 15)]

lemma lvl_length (d k : ℕ) : (lvl d k).length = 17 * k + 12 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [lvl, ih, stepB, mzB]; ring

def top (d : ℕ) : List Rule :=
  lvl d (d - 2) ++ stepB 1 (d + 1) (Zv d) (lvl d (d - 2)).length ++
    [.eq 1 (d + 1), .and ((lvl d (d - 2)).length + 8) (lvl d (d - 2)).length,
     .and ((lvl d (d - 2)).length + 7) (mI (d - 2)),
     .or ((lvl d (d - 2)).length + 9) ((lvl d (d - 2)).length + 10)]

def K (d : ℕ) : List Rule := if d = 1 then stepB 1 2 3 0 else top d

lemma dig_lt (n t a : ℕ) (hn : 1 ≤ n) : dig n t a < n := Nat.mod_lt _ (by omega)

lemma Ss_succ (d n k t : ℕ) (hn : 1 ≤ n) (hk : k + 2 ≤ d) :
    ((dig n t (d - (k + 1)) == dig n t (d + (d - (k + 1)))) && Ss d n k t ||
      decide (dig n t (d - (k + 1)) = dig n t (d + (d - (k + 1))) + 1) && Ms d n k t) = Ss d n (k + 1) t := by
  have hA : ∀ j, dA n t j < n := fun j => by unfold dA; omega
  have hB : ∀ j, dB d n t j < n := fun j => by unfold dB; omega
  unfold Ss Ms
  rw [show d - (k + 1 + 1) = d - (k + 2) by omega]
  have hv : ∀ g : ℕ → ℕ, val n g (d - (k + 2)) (k + 1 + 1) =
      g (d - (k + 2)) * n ^ (k + 1) + val n g (d - (k + 1)) (k + 1) := by
    intro g; rw [val_succ, show d - (k + 2) + 1 = d - (k + 1) by omega]
  rw [hv, hv]
  have hx := val_lt n (dA n t) hA (d - (k + 1)) (k + 1)
  have hy := val_lt n (dB d n t) hB (d - (k + 1)) (k + 1)
  have hsplit := succ_split (n ^ (k + 1)) (dA n t (d - (k + 2))) (dB d n t (d - (k + 2)))
    (val n (dA n t) (d - (k + 1)) (k + 1)) (val n (dB d n t) (d - (k + 1)) (k + 1)) hx hy
  have hdA : dA n t (d - (k + 2)) = n - 1 - dig n t (d - (k + 1)) := by
    unfold dA; rw [show d - (k + 2) + 1 = d - (k + 1) by omega]
  have hdB : dB d n t (d - (k + 2)) = n - 1 - dig n t (d + (d - (k + 1))) := by
    unfold dB; rw [show d + (d - (k + 2)) + 1 = d + (d - (k + 1)) by omega]
  have h1 := dig_lt n t (d - (k + 1)) hn
  have h2 := dig_lt n t (d + (d - (k + 1))) hn
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  rw [hsplit, hdA, hdB]
  omega

lemma Ms_succ (d n k t : ℕ) (hn : 1 ≤ n) (hk : k + 2 ≤ d) :
    (decide (dig n t (d - (k + 1)) = 0 ∧ dig n t (d + (d - (k + 1))) = n - 1) && Ms d n k t) =
      Ms d n (k + 1) t := by
  have hA : ∀ j, dA n t j < n := fun j => by unfold dA; omega
  have hB : ∀ j, dB d n t j < n := fun j => by unfold dB; omega
  unfold Ms
  rw [show d - (k + 1 + 1) = d - (k + 2) by omega]
  have hv : ∀ g : ℕ → ℕ, val n g (d - (k + 2)) (k + 1 + 1) =
      g (d - (k + 2)) * n ^ (k + 1) + val n g (d - (k + 1)) (k + 1) := by
    intro g; rw [val_succ, show d - (k + 2) + 1 = d - (k + 1) by omega]
  rw [hv, hv]
  have hx := val_lt n (dA n t) hA (d - (k + 1)) (k + 1)
  have hy := val_lt n (dB d n t) hB (d - (k + 1)) (k + 1)
  have hmax := max_split (n ^ (k + 1)) n (dA n t (d - (k + 2))) (val n (dA n t) (d - (k + 1)) (k + 1)) hx (hA _)
  have hz := zero_split (n ^ (k + 1)) (dB d n t (d - (k + 2))) (val n (dB d n t) (d - (k + 1)) (k + 1))
    (by positivity)
  have hdA : dA n t (d - (k + 2)) = n - 1 - dig n t (d - (k + 1)) := by
    unfold dA; rw [show d - (k + 2) + 1 = d - (k + 1) by omega]
  have hdB : dB d n t (d - (k + 2)) = n - 1 - dig n t (d + (d - (k + 1))) := by
    unfold dB; rw [show d + (d - (k + 2)) + 1 = d + (d - (k + 1)) by omega]
  have h1 := dig_lt n t (d - (k + 1)) hn
  have h2 := dig_lt n t (d + (d - (k + 1))) hn
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [show n ^ (k + 1 + 1) = n * n ^ (k + 1) by ring, hmax, hz, hdA, hdB]
  omega

lemma mI_le (k : ℕ) : 1 ≤ mI k ∧ mI k ≤ 17 * k + 12 := by
  cases k with
  | zero => simp [mI]
  | succ k => simp [mI]; omega

lemma append_old (c L : List ℕ) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ c.length) : getRel (c ++ L) j = getRel c j := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]

lemma tail_sem (n r m : ℕ) (prv c : List ℕ) (l mk p q : ℕ) (hl : c.length = l + 12) (hm1 : 1 ≤ mk) (hm2 : mk ≤ l)
    (hl1 : 1 ≤ l) (S M ST MZ : ℕ → Bool)
    (hS : getRel c l = maskOf (n ^ r) S) (hM : getRel c mk = maskOf (n ^ r) M)
    (hST : getRel c (l + 7) = maskOf (n ^ r) ST) (hMZ : getRel c (l + 12) = maskOf (n ^ r) MZ) :
    getRel (F n r m prv c [.eq p q, .and (l + 13) l, .and (l + 7) mk, .and (l + 12) mk, .or (l + 14) (l + 15)]) (l + 17) =
      maskOf (n ^ r) (fun t => ((dig n t p == dig n t q) && S t) || (ST t && M t)) ∧
    getRel (F n r m prv c [.eq p q, .and (l + 13) l, .and (l + 7) mk, .and (l + 12) mk, .or (l + 14) (l + 15)]) (l + 16) =
      maskOf (n ^ r) (fun t => MZ t && M t) := by
  simp only [F, List.foldl_cons, List.foldl_nil]
  set e13 := evalRule n r m prv c (.eq p q) with he13
  set c13 := c ++ [e13] with hc13
  set e14 := evalRule n r m prv c13 (.and (l + 13) l) with he14
  set c14 := c13 ++ [e14] with hc14
  set e15 := evalRule n r m prv c14 (.and (l + 7) mk) with he15
  set c15 := c14 ++ [e15] with hc15
  set e16 := evalRule n r m prv c15 (.and (l + 12) mk) with he16
  set c16 := c15 ++ [e16] with hc16
  set e17 := evalRule n r m prv c16 (.or (l + 14) (l + 15)) with he17
  have L13 : c13.length = l + 13 := by simp [c13, hl]
  have L14 : c14.length = l + 14 := by simp [c14, L13]
  have L15 : c15.length = l + 15 := by simp [c15, L14]
  have L16 : c16.length = l + 16 := by simp [c16, L15]
  have old15 : ∀ j, 1 ≤ j → j ≤ l + 12 → getRel c15 j = getRel c j := by
    intro j h1 h2
    show getRel (((c ++ [e13]) ++ [e14]) ++ [e15]) j = _
    rw [List.append_assoc, List.append_assoc, append_old _ _ _ h1 (by omega)]
  have old14 : ∀ j, 1 ≤ j → j ≤ l + 12 → getRel c14 j = getRel c j := by
    intro j h1 h2
    show getRel ((c ++ [e13]) ++ [e14]) j = _
    rw [List.append_assoc, append_old _ _ _ h1 (by omega)]
  have old13 : ∀ j, 1 ≤ j → j ≤ l + 12 → getRel c13 j = getRel c j := by
    intro j h1 h2
    exact append_old _ _ _ h1 (by omega)
  have g13 : getRel c13 (l + 13) = e13 := getRel_snoc_at _ _ _ (by omega)
  have g14 : getRel c16 (l + 14) = e14 := by
    show getRel (c15 ++ [e16]) (l + 14) = e14
    rw [append_old _ _ _ (by omega) (by omega)]
    show getRel (c14 ++ [e15]) (l + 14) = e14
    rw [append_old _ _ _ (by omega) (by omega)]
    show getRel (c13 ++ [e14]) (l + 14) = e14
    exact getRel_snoc_at _ _ _ (by omega)
  have g15 : getRel c16 (l + 15) = e15 := by
    show getRel (c15 ++ [e16]) (l + 15) = e15
    rw [append_old _ _ _ (by omega) (by omega)]
    show getRel (c14 ++ [e15]) (l + 15) = e15
    exact getRel_snoc_at _ _ _ (by omega)
  have g16 : getRel (c16 ++ [e17]) (l + 16) = e16 := by
    rw [append_old _ _ _ (by omega) (by omega)]
    exact getRel_snoc_at _ _ _ (by omega)
  have g17 : getRel (c16 ++ [e17]) (l + 17) = e17 := getRel_snoc_at _ _ _ (by omega)
  have v13 : e13 = maskOf (n ^ r) (fun t => dig n t p == dig n t q) := by rw [he13]; rfl
  have v14 : e14 = maskOf (n ^ r) (fun t => (dig n t p == dig n t q) && S t) := by
    rw [he14]; simp only [evalRule]; rw [g13, old13 l hl1 (by omega), hS, v13, maskOf_and]
  have v15 : e15 = maskOf (n ^ r) (fun t => ST t && M t) := by
    rw [he15]; simp only [evalRule]; rw [old14 _ (by omega) (by omega), old14 _ hm1 (by omega), hST, hM, maskOf_and]
  have v16 : e16 = maskOf (n ^ r) (fun t => MZ t && M t) := by
    rw [he16]; simp only [evalRule]; rw [old15 _ (by omega) (by omega), old15 _ hm1 (by omega), hMZ, hM, maskOf_and]
  refine ⟨?_, ?_⟩
  · show getRel (c16 ++ [e17]) (l + 17) = _
    rw [g17, he17]; simp only [evalRule]; rw [g14, g15, v14, v15, maskOf_or]
  · show getRel (c16 ++ [e17]) (l + 16) = _
    rw [g16, v16]

lemma toptail_sem (n r m : ℕ) (prv c : List ℕ) (l mk p q : ℕ) (hl : c.length = l + 7) (hm1 : 1 ≤ mk) (hm2 : mk ≤ l)
    (hl1 : 1 ≤ l) (S M ST : ℕ → Bool)
    (hS : getRel c l = maskOf (n ^ r) S) (hM : getRel c mk = maskOf (n ^ r) M)
    (hST : getRel c (l + 7) = maskOf (n ^ r) ST) :
    getRel (F n r m prv c [.eq p q, .and (l + 8) l, .and (l + 7) mk, .or (l + 9) (l + 10)]) (l + 11) =
      maskOf (n ^ r) (fun t => ((dig n t p == dig n t q) && S t) || (ST t && M t)) := by
  simp only [F, List.foldl_cons, List.foldl_nil]
  set e8 := evalRule n r m prv c (.eq p q) with he8
  set c8 := c ++ [e8] with hc8
  set e9 := evalRule n r m prv c8 (.and (l + 8) l) with he9
  set c9 := c8 ++ [e9] with hc9
  set e10 := evalRule n r m prv c9 (.and (l + 7) mk) with he10
  set c10 := c9 ++ [e10] with hc10
  set e11 := evalRule n r m prv c10 (.or (l + 9) (l + 10)) with he11
  have L8 : c8.length = l + 8 := by simp [c8, hl]
  have L9 : c9.length = l + 9 := by simp [c9, L8]
  have L10 : c10.length = l + 10 := by simp [c10, L9]
  have old9 : ∀ j, 1 ≤ j → j ≤ l + 7 → getRel c9 j = getRel c j := by
    intro j h1 h2
    show getRel ((c ++ [e8]) ++ [e9]) j = _
    rw [List.append_assoc, append_old _ _ _ h1 (by omega)]
  have g8 : getRel c8 (l + 8) = e8 := getRel_snoc_at _ _ _ (by omega)
  have g9 : getRel c10 (l + 9) = e9 := by
    show getRel (c9 ++ [e10]) (l + 9) = e9
    rw [append_old _ _ _ (by omega) (by omega)]
    show getRel (c8 ++ [e9]) (l + 9) = e9
    exact getRel_snoc_at _ _ _ (by omega)
  have g10 : getRel c10 (l + 10) = e10 := getRel_snoc_at _ _ _ (by omega)
  have g11 : getRel (c10 ++ [e11]) (l + 11) = e11 := getRel_snoc_at _ _ _ (by omega)
  have v8 : e8 = maskOf (n ^ r) (fun t => dig n t p == dig n t q) := by rw [he8]; rfl
  have v9 : e9 = maskOf (n ^ r) (fun t => (dig n t p == dig n t q) && S t) := by
    rw [he9]; simp only [evalRule]; rw [g8, append_old _ _ _ hl1 (by omega), hS, v8, maskOf_and]
  have v10 : e10 = maskOf (n ^ r) (fun t => ST t && M t) := by
    rw [he10]; simp only [evalRule]; rw [old9 _ (by omega) (by omega), old9 _ hm1 (by omega), hST, hM, maskOf_and]
  show getRel (c10 ++ [e11]) (l + 11) = _
  rw [g11, he11]; simp only [evalRule]; rw [g9, g10, v9, v10, maskOf_or]

lemma lvl_sem (d r n m : ℕ) (prv : List ℕ) (hn : 1 ≤ n) (hdr : 2 * d + 1 ≤ r) :
    ∀ k, k + 2 ≤ d →
      getRel (F n r m prv [] (lvl d k)) (lvl d k).length = maskOf (n ^ r) (Ss d n k) ∧
      getRel (F n r m prv [] (lvl d k)) (mI k) = maskOf (n ^ r) (Ms d n k) := by
  have hZ1 : 1 ≤ Zv d := by unfold Zv; omega
  have hZr : Zv d ≤ r := by unfold Zv; omega
  intro k
  induction k with
  | zero =>
    intro hd
    simp only [lvl]
    rw [F_append]
    obtain ⟨hl5, hm⟩ := mzB_sem n r m prv [] 0 d (d + d) (Zv d) rfl hn (by omega) (by omega) hZ1 hZr
      (by unfold Zv; omega) (by unfold Zv; omega)
    obtain ⟨hl12, hs⟩ := stepB_sem n r m prv _ 5 d (d + d) (Zv d) (by rw [hl5]) hn (by omega) (by omega) hZ1 hZr
      (by unfold Zv; omega) (by unfold Zv; omega)
    refine ⟨?_, ?_⟩
    · rw [show (mzB d (d + d) (Zv d) 0 ++ stepB d (d + d) (Zv d) 5).length = 5 + 7 by simp [stepB, mzB], hs]
      apply maskOf_ext
      intro t _
      unfold Ss
      simp only [Nat.zero_add, val, List.range'_one, List.foldl_cons, List.foldl_nil, Nat.zero_mul, dA, dB]
      rw [show d - 1 + 1 = d by omega, show d + (d - 1) + 1 = d + d by omega]
      have h1 := dig_lt n t d hn
      have h2 := dig_lt n t (d + d) hn
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      omega
    · show getRel (F n r m prv (F n r m prv [] (mzB d (d + d) (Zv d) 0)) (stepB d (d + d) (Zv d) 5)) (0 + 5) = _
      rw [F_old _ _ _ _ _ _ _ (by omega) (by omega), hm]
      apply maskOf_ext
      intro t _
      unfold Ms
      simp only [Nat.zero_add, val, List.range'_one, List.foldl_cons, List.foldl_nil, Nat.zero_mul, dA, dB, pow_one]
      rw [show d - 1 + 1 = d by omega, show d + (d - 1) + 1 = d + d by omega]
      have h1 := dig_lt n t d hn
      have h2 := dig_lt n t (d + d) hn
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      omega
  | succ k ih =>
    intro hk
    obtain ⟨hS, hM⟩ := ih (by omega)
    have hlk := lvl_length d k
    have ⟨hm1, hm2⟩ := mI_le k
    have hi1 : 1 ≤ d - (k + 1) := by omega
    have hc0 : (F n r m prv [] (lvl d k)).length = (lvl d k).length := by rw [F_length]; simp
    obtain ⟨hl7, hst⟩ := stepB_sem n r m prv (F n r m prv [] (lvl d k)) (lvl d k).length (d - (k + 1))
      (d + (d - (k + 1))) (Zv d) (by rw [F_length]; simp) hn hi1 (by omega) hZ1 hZr
      (by unfold Zv; omega) (by unfold Zv; omega)
    obtain ⟨hl12, hmz⟩ := mzB_sem n r m prv (F n r m prv (F n r m prv [] (lvl d k)) (stepB (d - (k + 1))
      (d + (d - (k + 1))) (Zv d) (lvl d k).length)) ((lvl d k).length + 7) (d - (k + 1))
      (d + (d - (k + 1))) (Zv d) hl7 hn hi1 (by omega) hZ1 hZr (by unfold Zv; omega) (by unfold Zv; omega)
    have ht := tail_sem n r m prv _ (lvl d k).length (mI k) (d - (k + 1)) (d + (d - (k + 1))) hl12 hm1
      (by omega) (by omega) (Ss d n k) (Ms d n k) _ _
      (by rw [F_old _ _ _ _ _ _ _ (by omega) (by omega), F_old _ _ _ _ _ _ _ (by omega) (by omega)]; exact hS)
      (by rw [F_old _ _ _ _ _ _ _ (by omega) (by omega), F_old _ _ _ _ _ _ _ (by omega) (by omega)]; exact hM)
      (by rw [F_old _ _ _ _ _ _ _ (by omega) (by omega)]; exact hst) hmz
    have hlen : (lvl d (k + 1)).length = (lvl d k).length + 17 := by rw [lvl_length, lvl_length]; ring
    have hmI : mI (k + 1) = (lvl d k).length + 16 := by rw [lvl_length]; simp [mI]
    have hunf : F n r m prv [] (lvl d (k + 1)) = F n r m prv (F n r m prv (F n r m prv (F n r m prv [] (lvl d k))
        (stepB (d - (k + 1)) (d + (d - (k + 1))) (Zv d) (lvl d k).length))
        (mzB (d - (k + 1)) (d + (d - (k + 1))) (Zv d) ((lvl d k).length + 7)))
        [.eq (d - (k + 1)) (d + (d - (k + 1))), .and ((lvl d k).length + 13) (lvl d k).length,
         .and ((lvl d k).length + 7) (mI k), .and ((lvl d k).length + 12) (mI k),
         .or ((lvl d k).length + 14) ((lvl d k).length + 15)] := by
      rw [lvl, F_append, F_append, F_append]
    rw [hunf, hlen, hmI, ht.1, ht.2]
    refine ⟨?_, ?_⟩
    · apply congrArg; funext t; exact Ss_succ d n k t hn (by omega)
    · apply congrArg; funext t; exact Ms_succ d n k t hn (by omega)

lemma wfAux_append (r D : ℕ) (o : Bool) (L X : List Rule) (j : ℕ) :
    wfAux r D o j (L ++ X) = (wfAux r D o j L && wfAux r D o (j + L.length) X) := by
  induction L generalizing j with
  | nil => simp [wfAux]
  | cons x xs ih =>
    simp only [List.cons_append, wfAux, ih, List.length_cons, Bool.and_assoc]
    rw [show j + 1 + xs.length = j + (xs.length + 1) by omega]

lemma lvl_wf (d r D : ℕ) (hdr : 2 * d + 1 ≤ r) : ∀ k, k + 2 ≤ d → wfAux r D true 0 (lvl d k) = true := by
  have hZ : 1 ≤ Zv d ∧ Zv d ≤ r := by unfold Zv; omega
  intro k
  induction k with
  | zero =>
    intro hd
    simp only [lvl]
    rw [wfAux_append, wf_mzB r D d (d + d) (Zv d) 0 (by omega) (by omega) hZ]
    simp only [Bool.true_and]
    exact wf_stepB r D d (d + d) (Zv d) 5 (by omega) (by omega) hZ
  | succ k ih =>
    intro hk
    have hlk := lvl_length d k
    have ⟨hm1, hm2⟩ := mI_le k
    have h1 := wf_stepB r D (d - (k + 1)) (d + (d - (k + 1))) (Zv d) (lvl d k).length (by omega) (by omega) hZ
    have h2 := wf_mzB r D (d - (k + 1)) (d + (d - (k + 1))) (Zv d) ((lvl d k).length + 7) (by omega) (by omega) hZ
    have e1 : ∀ p q Z l, (stepB p q Z l).length = 7 := fun _ _ _ _ => rfl
    rw [lvl, wfAux_append, wfAux_append, wfAux_append, ih (by omega)]
    simp only [List.length_append, Nat.zero_add, e1, h1, h2, Bool.true_and]
    simp [wfAux, mzB]
    omega

end PEqualNP.Outside.L_lib_24712

open PEqualNP.Outside.L_lib_24712 in
theorem PEqualNP.Outside.L_lib_24712 : (
  ∀ d r : ℕ, 1 ≤ d → 2 * d + 1 ≤ r →
    ∃ K : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed r true K = true ∧ K.length ≤ 5 * d * d + 3 * d ∧
    ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
      PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m K k (K.map fun _ => 0)) K.length =
        PEqualNP.UniformTemplate.maskOf (n ^ r) (fun t => decide ((List.range d).foldl (fun acc j => acc * n + (n - 1 - PEqualNP.UniformTemplate.dig n t (d + j + 1))) 0 = (List.range d).foldl (fun acc j => acc * n + (n - 1 - PEqualNP.UniformTemplate.dig n t (j + 1))) 0 + 1))
  ) := by
  intro d r hd hdr
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  ·
    obtain rfl : d = 1 := by omega
    refine ⟨stepB 1 2 3 0, ?_, by simp [stepB], ?_⟩
    · unfold PEqualNP.UniformTemplate.WellFormed
      rw [wf_stepB r _ 1 2 3 0 (by omega) (by omega) (by omega)]
      rfl
    · intro n m k hn hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨prv, hprv⟩ := iter_eq_round n r m (stepB 1 2 3 0) k' _
      rw [hprv]
      have h := (stepB_sem n r m prv [] 0 1 2 3 rfl hn (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)).2
      rw [show (stepB 1 2 3 0).length = 0 + 7 from rfl]
      refine (h.trans ?_)
      apply maskOf_ext
      intro t _
      simp only [List.range_one, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
      have h1 := dig_lt n t 1 hn
      have h2 := dig_lt n t 2 hn
      have e2 : PEqualNP.UniformTemplate.dig n t (1 + 0 + 1) = PEqualNP.UniformTemplate.dig n t 2 := rfl
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      omega
  · have hlk := lvl_length d (d - 2)
    have ⟨hm1, hm2⟩ := mI_le (d - 2)
    have hZ : 1 ≤ Zv d ∧ Zv d ≤ r := by unfold Zv; omega
    refine ⟨top d, ?_, ?_, ?_⟩
    · have hw : ∀ D, PEqualNP.UniformTemplate.wfAux r D true 0 (top d) = true := by
        intro D
        have h1 := wf_stepB r D 1 (d + 1) (Zv d) (lvl d (d - 2)).length (by omega) (by omega) hZ
        have e1 : ∀ p q Z l, (stepB p q Z l).length = 7 := fun _ _ _ _ => rfl
        unfold top
        rw [wfAux_append, wfAux_append, lvl_wf d r D hdr (d - 2) (by omega)]
        simp only [List.length_append, Nat.zero_add, e1, h1, Bool.true_and]
        simp [PEqualNP.UniformTemplate.wfAux]
        omega
      have hne : (top d).isEmpty = false := by
        cases h : top d with
        | nil => have := congrArg List.length h; simp [top, stepB] at this
        | cons _ _ => rfl
      unfold PEqualNP.UniformTemplate.WellFormed
      rw [hw, hne]
      rfl
    · unfold top
      simp only [List.length_append, lvl_length, stepB, List.length_cons, List.length_nil]
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
    · intro n m k hn hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨prv, hprv⟩ := iter_eq_round n r m (top d) k' _
      rw [hprv]
      obtain ⟨hS, hM⟩ := lvl_sem d r n m prv hn hdr (d - 2) (by omega)
      have hc0 : (F n r m prv [] (lvl d (d - 2))).length = (lvl d (d - 2)).length := by rw [F_length]; simp
      obtain ⟨hl7, hst⟩ := stepB_sem n r m prv (F n r m prv [] (lvl d (d - 2))) (lvl d (d - 2)).length 1
        (d + 1) (Zv d) (by rw [F_length]; simp) hn (by omega) (by omega) hZ.1 hZ.2
        (by unfold Zv; omega) (by unfold Zv; omega)
      have ht := toptail_sem n r m prv _ (lvl d (d - 2)).length (mI (d - 2)) 1 (d + 1) hl7 hm1 (by omega)
        (by omega) (Ss d n (d - 2)) (Ms d n (d - 2)) _
        (by rw [F_old _ _ _ _ _ _ _ (by omega) (by omega)]; exact hS)
        (by rw [F_old _ _ _ _ _ _ _ (by omega) (by omega)]; exact hM) hst
      have hunf : PEqualNP.UniformTemplate.round n r m (top d) prv = F n r m prv (F n r m prv (F n r m prv []
          (lvl d (d - 2))) (stepB 1 (d + 1) (Zv d) (lvl d (d - 2)).length))
          [.eq 1 (d + 1), .and ((lvl d (d - 2)).length + 8) (lvl d (d - 2)).length,
           .and ((lvl d (d - 2)).length + 7) (mI (d - 2)),
           .or ((lvl d (d - 2)).length + 9) ((lvl d (d - 2)).length + 10)] := by
        show F n r m prv [] (top d) = _
        rw [top, F_append, F_append]
      have hlen : (top d).length = (lvl d (d - 2)).length + 11 := by
        simp [top, stepB]
      rw [hunf, hlen, ht]
      apply maskOf_ext
      intro t _
      have hs := Ss_succ d n (d - 2) t hn (by omega)
      rw [show d - (d - 2 + 1) = 1 by omega] at hs
      rw [hs]
      unfold Ss
      rw [show d - (d - 2 + 1 + 1) = 0 by omega, show d - 2 + 1 + 1 = d by omega]
      simp only [val, dA, dB, List.range_eq_range']
      rfl
