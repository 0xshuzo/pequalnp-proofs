import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24606
open PEqualNP.UniformTemplate

theorem decomp (n t P : ℕ) :
    t = t / (n * P) * (n * P) + (t / P % n) * P + t % P := by
  have h1 : t / P = t / P / n * n + t / P % n := (Nat.div_add_mod' (t / P) n).symm
  have h2 : t / P / n = t / (n * P) := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
  have h3 : t = t / P * P + t % P := (Nat.div_add_mod' t P).symm
  calc t = t / P * P + t % P := h3
    _ = (t / P / n * n + t / P % n) * P + t % P := by rw [← h1]
    _ = t / (n * P) * (n * P) + (t / P % n) * P + t % P := by rw [h2]; ring

theorem setDig_eq (n t a v : ℕ) (hn : 0 < n) :
    setDig n t a v = t / (n * n ^ (a - 1)) * (n * n ^ (a - 1)) + v * n ^ (a - 1) + t % n ^ (a - 1) := by
  have hP : 0 < n ^ (a - 1) := Nat.pow_pos hn
  have hd := decomp n t (n ^ (a - 1))
  unfold setDig dig
  generalize t / (n * n ^ (a - 1)) * (n * n ^ (a - 1)) = X at *
  generalize t / n ^ (a - 1) % n * n ^ (a - 1) = Y at *
  generalize t % n ^ (a - 1) = Z at *
  omega

theorem dig_setDig_same (n t a v : ℕ) (hn : 0 < n) (hv : v < n) :
    dig n (setDig n t a v) a = v := by
  have hP : 0 < n ^ (a - 1) := Nat.pow_pos hn
  rw [setDig_eq n t a v hn]
  unfold dig
  set P := n ^ (a - 1)
  have hL : t % P < P := Nat.mod_lt _ hP
  have : (t / (n * P) * (n * P) + v * P + t % P) / P = t / (n * P) * n + v := by
    rw [show t / (n * P) * (n * P) + v * P + t % P = t % P + (t / (n * P) * n + v) * P by ring]
    rw [Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hL, zero_add]
  rw [this, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

theorem setDig_lt (n t a v r : ℕ) (hn : 0 < n) (ht : t < n ^ r) (ha : 1 ≤ a) (har : a ≤ r)
    (hv : v < n) : setDig n t a v < n ^ r := by
  have hP : 0 < n ^ (a - 1) := Nat.pow_pos hn
  rw [setDig_eq n t a v hn]
  set P := n ^ (a - 1)
  have hnP : n * P = n ^ a := by
    simp only [P]; rw [← pow_succ']; congr 1; omega
  have hrr : n ^ r = n ^ a * n ^ (r - a) := by rw [← pow_add]; congr 1; omega
  have hH : t / (n * P) < n ^ (r - a) := by
    rw [Nat.div_lt_iff_lt_mul (by rw [hnP]; exact Nat.pow_pos hn), hnP, Nat.mul_comm, ← hrr]
    exact ht
  have hL : t % P < P := Nat.mod_lt _ hP
  have hlow : v * P + t % P < n * P := by
    calc v * P + t % P < v * P + P := by omega
      _ = (v + 1) * P := by ring
      _ ≤ n * P := Nat.mul_le_mul_right _ hv
  calc t / (n * P) * (n * P) + v * P + t % P < t / (n * P) * (n * P) + n * P := by omega
    _ = (t / (n * P) + 1) * (n * P) := by ring
    _ ≤ n ^ (r - a) * (n * P) := Nat.mul_le_mul_right _ hH
    _ = n ^ r := by rw [hnP, hrr, Nat.mul_comm]

theorem low_lt (n P v L : ℕ) (hv : v < n) (hL : L < P) : v * P + L < n * P := by
  calc v * P + L < v * P + P := by omega
    _ = (v + 1) * P := by ring
    _ ≤ n * P := Nat.mul_le_mul_right _ hv

theorem dig_setDig_other (n t a b v : ℕ) (hn : 0 < n) (hv : v < n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a ≠ b) : dig n (setDig n t a v) b = dig n t b := by
  have hP : 0 < n ^ (a - 1) := Nat.pow_pos hn
  have hd := decomp n t (n ^ (a - 1))
  rw [setDig_eq n t a v hn]
  set P := n ^ (a - 1) with hPdef
  set H := t / (n * P)
  set d := t / P % n
  set L := t % P
  have hL : L < P := Nat.mod_lt _ hP
  have hdn : d < n := Nat.mod_lt _ hn
  unfold dig
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  ·
    have hpow : n ^ (b - 1) = n * P * n ^ (b - 1 - a) := by
      rw [hPdef, ← pow_succ', ← pow_add]; congr 1; omega
    have hnP : 0 < n * P := Nat.mul_pos hn hP
    have k1 : (H * (n * P) + v * P + L) / (n * P) = H := by
      rw [show H * (n * P) + v * P + L = (v * P + L) + H * (n * P) by ring,
        Nat.add_mul_div_right _ _ hnP, Nat.div_eq_of_lt (low_lt n P v L hv hL), zero_add]
    have k2 : t / (n * P) = H := rfl
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul t, k1]
  ·
    have hpow : P = n ^ (b - 1) * (n * n ^ (a - 1 - b)) := by
      rw [hPdef, ← pow_succ', ← pow_add]; congr 1; omega
    have hQ : 0 < n ^ (b - 1) := Nat.pow_pos hn
    have e1 : H * (n * P) + v * P + L = L + n ^ (b - 1) * (n * (H * n * n ^ (a - 1 - b) + v * n ^ (a - 1 - b))) := by
      rw [hpow]; ring
    have e2 : t = L + n ^ (b - 1) * (n * (H * n * n ^ (a - 1 - b) + d * n ^ (a - 1 - b))) := by
      conv_lhs => rw [hd]
      rw [hpow]; ring
    rw [e1, Nat.add_mul_div_left _ _ hQ, Nat.add_mul_mod_self_left]
    conv_rhs => rw [e2]
    rw [Nat.add_mul_div_left _ _ hQ, Nat.add_mul_mod_self_left]

theorem ext_digits (n : ℕ) (hn : 0 < n) : ∀ (r t t' : ℕ), t < n ^ r → t' < n ^ r →
    (∀ b, 1 ≤ b → b ≤ r → dig n t b = dig n t' b) → t = t'
  | 0, t, t', ht, ht', _ => by simp at ht ht'; omega
  | r + 1, t, t', ht, ht', h => by
    have h1 := h 1 le_rfl (by omega)
    simp only [dig, Nat.sub_self, pow_zero, Nat.div_one] at h1
    have hq : t / n < n ^ r := by
      rw [Nat.div_lt_iff_lt_mul hn]; rw [pow_succ] at ht; exact ht
    have hq' : t' / n < n ^ r := by
      rw [Nat.div_lt_iff_lt_mul hn]; rw [pow_succ] at ht'; exact ht'
    have ih := ext_digits n hn r (t / n) (t' / n) hq hq' (by
      intro b hb1 hbr
      have := h (b + 1) (by omega) (by omega)
      simp only [dig, Nat.div_div_eq_div_mul] at this ⊢
      rw [show n * n ^ (b - 1) = n ^ (b + 1 - 1) by rw [← pow_succ']; congr 1; omega]
      exact this)
    rw [← Nat.div_add_mod t n, ← Nat.div_add_mod t' n, ih, h1]

end PEqualNP.Outside.L_lib_24606

namespace PEqualNP.Outside.L_lib_24606
open PEqualNP.UniformTemplate

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

theorem maskOf_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_maskOf]
  simp; omega

def Bdd (N : ℕ) (L : List ℕ) : Prop := ∀ x ∈ L, x < 2 ^ N

theorem getRel_lt {N : ℕ} {L : List ℕ} (h : Bdd N L) (i : ℕ) : getRel L i < 2 ^ N := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases hx : L[i - 1]? with
  | none => simp
  | some x => simp; exact h x (List.mem_of_getElem? hx)

theorem evalRule_lt (n r m : ℕ) (prv cur : List ℕ) (hp : Bdd (n ^ r) prv) (hc : Bdd (n ^ r) cur)
    (rl : Rule) : evalRule n r m prv cur rl < 2 ^ (n ^ r) := by
  cases rl with
  | E a b => exact maskOf_lt _ _
  | eq a b => exact maskOf_lt _ _
  | lt a b => exact maskOf_lt _ _
  | and i k => exact Nat.and_lt_two_pow _ (getRel_lt hc k)
  | or i k => exact Nat.or_lt_two_pow (getRel_lt hc i) (getRel_lt hc k)
  | ex a i => exact maskOf_lt _ _
  | not i => exact Nat.xor_lt_two_pow (by have := Nat.two_pow_pos (n ^ r); omega) (getRel_lt hc i)
  | prev i => exact getRel_lt hp i

theorem fold_bdd (n r m : ℕ) (prv : List ℕ) (hp : Bdd (n ^ r) prv) :
    ∀ (rules : List Rule) (cur : List ℕ), Bdd (n ^ r) cur →
      Bdd (n ^ r) (rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur)
  | [], cur, hc => hc
  | rl :: rest, cur, hc => by
    rw [List.foldl_cons]
    apply fold_bdd n r m prv hp rest
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hc x h
    · simp at h; subst h; exact evalRule_lt n r m prv cur hp hc rl

theorem round_bdd (n r m : ℕ) (T : List Rule) (prv : List ℕ) (hp : Bdd (n ^ r) prv) :
    Bdd (n ^ r) (PEqualNP.UniformTemplate.round n r m T prv) :=
  fold_bdd n r m prv hp T [] (by intro x hx; simp at hx)

theorem iter_bdd (n r m : ℕ) (T : List Rule) : ∀ (k : ℕ) (s : List ℕ), Bdd (n ^ r) s →
    Bdd (n ^ r) (iter n r m T k s)
  | 0, s, h => h
  | k + 1, s, h => iter_bdd n r m T k _ (round_bdd n r m T s h)

theorem iter_succ' (n r m : ℕ) (T : List Rule) : ∀ (k : ℕ) (s : List ℕ),
    iter n r m T (k + 1) s = PEqualNP.UniformTemplate.round n r m T (iter n r m T k s)
  | 0, s => rfl
  | k + 1, s => by
    rw [iter, iter_succ' n r m T k, iter]

theorem fold_length (n r m : ℕ) (prv : List ℕ) : ∀ (rules : List Rule) (cur : List ℕ),
    (rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur).length = cur.length + rules.length
  | [], cur => by simp
  | rl :: rest, cur => by
    rw [List.foldl_cons, fold_length n r m prv rest]; simp; ring

theorem fold_prefix (n r m : ℕ) (prv : List ℕ) : ∀ (rules : List Rule) (cur : List ℕ),
    ∃ tail, rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur = cur ++ tail
  | [], cur => ⟨[], by simp⟩
  | rl :: rest, cur => by
    rw [List.foldl_cons]
    obtain ⟨tail, h⟩ := fold_prefix n r m prv rest (cur ++ [evalRule n r m prv cur rl])
    exact ⟨evalRule n r m prv cur rl :: tail, by rw [h]; simp⟩

def exRel (n r a w : ℕ) : ℕ := maskOf (n ^ r) fun t => (List.range n).any fun v => Nat.testBit w (setDig n t a v)

def E (n r c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => exRel n r (j + 1) (E n r c j)

theorem getRel_last (L : List ℕ) (x : ℕ) : getRel (L ++ [x]) (L.length + 1) = x := by
  simp [getRel]

theorem fold_exs (n r m : ℕ) (prv : List ℕ) (len : ℕ) (cur : List ℕ) (hlen : cur.length = len + 1)
    (c : ℕ) (hc : getRel cur (len + 1) = c) : ∀ j : ℕ,
    let X := ((List.range j).map (fun i => Rule.ex (i + 1) (len + 1 + i))).foldl
      (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur
    X.length = len + 1 + j ∧ getRel X (len + 1 + j) = E n r c j
  | 0 => by simp [hlen, hc, E]
  | j + 1 => by
    obtain ⟨ih1, ih2⟩ := fold_exs n r m prv len cur hlen c hc j
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
      List.foldl_cons, List.foldl_nil] at ih1 ih2 ⊢
    set X := ((List.range j).map (fun i => Rule.ex (i + 1) (len + 1 + i))).foldl
      (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur
    refine ⟨by simp [ih1]; ring, ?_⟩
    have : len + 1 + (j + 1) = X.length + 1 := by rw [ih1]; omega
    rw [this, getRel_last]
    simp only [evalRule, E, exRel]
    rw [ih2]

end PEqualNP.Outside.L_lib_24606

namespace PEqualNP.Outside.L_lib_24606
open PEqualNP.UniformTemplate

theorem E_lt (n r c : ℕ) (hc : c < 2 ^ (n ^ r)) : ∀ j, E n r c j < 2 ^ (n ^ r)
  | 0 => hc
  | j + 1 => maskOf_lt _ _

theorem E_zero (n r : ℕ) : ∀ j, E n r 0 j = 0
  | 0 => rfl
  | j + 1 => by
    simp only [E, exRel, E_zero n r j]
    apply Nat.eq_of_testBit_eq
    intro i
    simp [testBit_maskOf]

theorem E_full (n r c : ℕ) (hn : 0 < n) (hc0 : c ≠ 0) (hc : c < 2 ^ (n ^ r)) :
    E n r c r = 2 ^ (n ^ r) - 1 := by
  obtain ⟨t0, h0⟩ := Nat.exists_testBit_of_ne_zero hc0
  have ht0 : t0 < n ^ r := by
    by_contra hge
    have : c < 2 ^ t0 := lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow this] at h0
    exact absurd h0 (by simp)
  have claim : ∀ i, i ≤ r → ∀ t, t < n ^ r → (∀ b, i < b → b ≤ r → dig n t b = dig n t0 b) →
      Nat.testBit (E n r c i) t = true := by
    intro i
    induction i with
    | zero =>
      intro _ t ht h
      have := PEqualNP.Outside.L_lib_24606.ext_digits n hn r t t0 ht ht0 (fun b hb1 hbr => h b (by omega) hbr)
      subst this
      exact h0
    | succ i ih =>
      intro hir t ht h
      simp only [E, exRel, testBit_maskOf, ht, decide_true, Bool.true_and]
      rw [List.any_eq_true]
      refine ⟨dig n t0 (i + 1), List.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
      apply ih (by omega)
      · exact PEqualNP.Outside.L_lib_24606.setDig_lt n t (i + 1) _ r hn ht (by omega) hir (Nat.mod_lt _ hn)
      · intro b hb hbr
        rcases Nat.eq_or_lt_of_le hb with heq | hlt
        · subst heq
          exact PEqualNP.Outside.L_lib_24606.dig_setDig_same n t (i + 1) _ hn (Nat.mod_lt _ hn)
        · rw [PEqualNP.Outside.L_lib_24606.dig_setDig_other n t (i + 1) b (dig n t0 (i + 1)) hn (Nat.mod_lt _ hn) (by omega) (by omega)
            (by omega)]
          exact h b (by omega) hbr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hi : i < n ^ r
  · rw [claim r le_rfl i hi (fun b hb hbr => absurd hbr (by omega))]
    simp [hi]
  · have hlt : E n r c r < 2 ^ i :=
      lt_of_lt_of_le (E_lt n r c hc r) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow hlt]
    simp [hi]

theorem xor_zero_iff (N w : ℕ) (hw : w < 2 ^ N) : (2 ^ N - 1) ^^^ w = 0 ↔ w = 2 ^ N - 1 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have := congrArg (fun x => Nat.testBit x i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at this
    revert this
    cases Nat.testBit (2 ^ N - 1) i <;> cases Nat.testBit w i <;> simp
  · intro h; rw [h, Nat.xor_self]

end PEqualNP.Outside.L_lib_24606

namespace PEqualNP.Outside.L_lib_24606
open PEqualNP.UniformTemplate

theorem round_struct (n r m : ℕ) (A : List Rule) (hA : A ≠ []) (prv : List ℕ) :
    let T := A ++ (Rule.not A.length :: (List.range r).map (fun i => Rule.ex (i + 1) (A.length + 1 + i)))
    let cur0 := A.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) []
    let s := PEqualNP.UniformTemplate.round n r m T prv
    getRel s A.length = getRel cur0 A.length ∧
      getRel s T.length = E n r ((2 ^ (n ^ r) - 1) ^^^ getRel cur0 A.length) r := by
  intro T cur0 s
  have hlen0 : cur0.length = A.length := by
    have := fold_length n r m prv A []; simpa using this
  set c := (2 ^ (n ^ r) - 1) ^^^ getRel cur0 A.length with hcdef
  set cur1 := cur0 ++ [c] with hcur1
  have hs : s = ((List.range r).map (fun i => Rule.ex (i + 1) (A.length + 1 + i))).foldl
      (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur1 := by
    simp only [s, T, PEqualNP.UniformTemplate.round, List.foldl_append, List.foldl_cons]
    rfl
  have hlen1 : cur1.length = A.length + 1 := by simp [hcur1, hlen0]
  have hc1 : getRel cur1 (A.length + 1) = c := by rw [hcur1, ← hlen0, getRel_last]
  obtain ⟨hX1, hX2⟩ := fold_exs n r m prv A.length cur1 hlen1 c hc1 r
  refine ⟨?_, ?_⟩
  · obtain ⟨tail, htail⟩ := fold_prefix n r m prv
      ((List.range r).map (fun i => Rule.ex (i + 1) (A.length + 1 + i))) cur1
    rw [hs, htail, hcur1, List.append_assoc]
    have hpos : 0 < A.length := List.length_pos_iff.mpr hA
    unfold getRel
    rw [List.getD_append _ _ _ _ (by omega)]
  · have hT : T.length = A.length + 1 + r := by simp [T]; ring
    rw [hT, hs]
    exact hX2

end PEqualNP.Outside.L_lib_24606

theorem PEqualNP.Outside.L_lib_24606 : (
  ∀ (n r m k : ℕ) (A : List PEqualNP.UniformTemplate.Rule), 1 ≤ n → 1 ≤ k → A ≠ [] →
    let T : List PEqualNP.UniformTemplate.Rule :=
      A ++ (PEqualNP.UniformTemplate.Rule.not A.length ::
        (List.range r).map (fun i => PEqualNP.UniformTemplate.Rule.ex (i + 1) (A.length + 1 + i)));
    let s : List ℕ := PEqualNP.UniformTemplate.iter n r m T k (T.map fun _ => 0);
    PEqualNP.UniformTemplate.getRel s T.length = (if PEqualNP.UniformTemplate.getRel s A.length = 2 ^ (n ^ r) - 1 then 0 else 2 ^ (n ^ r) - 1)
  ) := by
  intro n r m k A hn hk hA T s
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set prv := PEqualNP.UniformTemplate.iter n r m T k' (T.map fun _ => 0) with hprv
  have hbprv : PEqualNP.Outside.L_lib_24606.Bdd (n ^ r) prv := by
    apply PEqualNP.Outside.L_lib_24606.iter_bdd
    intro x hx
    simp at hx
    obtain ⟨_, _, rfl⟩ := hx
    exact Nat.two_pow_pos _
  have hs : s = PEqualNP.UniformTemplate.round n r m T prv := PEqualNP.Outside.L_lib_24606.iter_succ' n r m T k' _
  obtain ⟨h1, h2⟩ := PEqualNP.Outside.L_lib_24606.round_struct n r m A hA prv
  rw [hs]
  rw [h1, h2]
  set cur0 := A.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]) []
  have hw : PEqualNP.UniformTemplate.getRel cur0 A.length < 2 ^ (n ^ r) :=
    PEqualNP.Outside.L_lib_24606.getRel_lt (PEqualNP.Outside.L_lib_24606.fold_bdd n r m prv hbprv A [] (by intro x hx; simp at hx)) _
  have hc : (2 ^ (n ^ r) - 1) ^^^ PEqualNP.UniformTemplate.getRel cur0 A.length < 2 ^ (n ^ r) :=
    Nat.xor_lt_two_pow (by have := Nat.two_pow_pos (n ^ r); omega) hw
  by_cases hfull : PEqualNP.UniformTemplate.getRel cur0 A.length = 2 ^ (n ^ r) - 1
  · rw [if_pos hfull, (PEqualNP.Outside.L_lib_24606.xor_zero_iff _ _ hw).mpr hfull, PEqualNP.Outside.L_lib_24606.E_zero]
  · rw [if_neg hfull]
    exact PEqualNP.Outside.L_lib_24606.E_full n r _ (by omega) (fun h => hfull ((PEqualNP.Outside.L_lib_24606.xor_zero_iff _ _ hw).mp h)) hc
