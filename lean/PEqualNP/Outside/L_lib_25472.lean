import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25472_aux.A

open PEqualNP.UniformTemplate

private theorem dig_succ (n t k : ℕ) : dig n t (k + 2) = dig n (t / n) (k + 1) := by
  simp only [dig, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega]
  rw [Nat.div_div_eq_div_mul, pow_succ']

private theorem dig_first (n t : ℕ) : dig n t 1 = t % n := by simp [dig]

private theorem digit_mul_le (n t k : ℕ) : dig n t (k + 1) * n ^ k ≤ t := by
  simp only [dig, Nat.add_sub_cancel]
  exact (Nat.mul_le_mul_right _ (Nat.mod_le _ _)).trans (Nat.div_mul_le_self _ _)

private theorem set_first (n t v : ℕ) : setDig n t 1 v = v + n * (t / n) := by
  simp only [setDig, dig_first, Nat.sub_self, pow_zero, Nat.mul_one]
  have h := Nat.mod_add_div t n
  omega

private theorem set_succ (n t k v : ℕ) :
    setDig n t (k + 2) v = t % n + n * setDig n (t / n) (k + 1) v := by
  let x := dig n (t / n) (k + 1) * n ^ k
  have hx : x ≤ t / n := digit_mul_le n _ k
  simp only [setDig, dig_succ, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega,
    pow_succ', ← Nat.mul_left_comm]
  change t - n * x + n * (v * n ^ k) = t % n + n * (t / n - x + v * n ^ k)
  rw [Nat.mul_add, Nat.mul_sub_left_distrib]
  have h := Nat.mod_add_div t n
  have hmul := Nat.mul_le_mul_left n hx
  omega

private theorem join_div {n v q : ℕ} (hn : 0 < n) (hv : v < n) :
    (v + n * q) / n = q := by
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hv, Nat.zero_add]

private theorem join_mod {n v q : ℕ} (hv : v < n) : (v + n * q) % n = v := by
  simp [Nat.mod_eq_of_lt hv]

private theorem join_lt {n v q M : ℕ} (hv : v < n) (hq : q < M) :
    v + n * q < n * M := by
  calc
    v + n * q < n * (q + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ n * M := Nat.mul_le_mul_left n hq

private theorem set_lt {n r t a v : ℕ} (hn : 0 < n) (ht : t < n ^ r)
    (ha : a < r) (hv : v < n) : setDig n t (a + 1) v < n ^ r := by
  induction a generalizing r t with
  | zero =>
    obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [pow_succ'] at ht ⊢
    rw [set_first]
    exact join_lt hv ((Nat.div_lt_iff_lt_mul hn).2 (by simpa [Nat.mul_comm] using ht))
  | succ a ih =>
    obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [pow_succ'] at ht ⊢
    rw [set_succ]
    exact join_lt (Nat.mod_lt _ hn)
      (ih ((Nat.div_lt_iff_lt_mul hn).2 (by simpa [Nat.mul_comm] using ht)) (by omega))

private theorem dig_set {n t a b v : ℕ} (hn : 0 < n) (hv : v < n) :
    dig n (setDig n t (a + 1) v) (b + 1) = if a = b then v else dig n t (b + 1) := by
  induction a generalizing b t with
  | zero =>
    cases b with
    | zero => simp [set_first, dig_first, join_mod hv]
    | succ b => simp [set_first, dig_succ, join_div hn hv]
  | succ a ih =>
    cases b with
    | zero => simp [set_succ, dig_first, join_mod (Nat.mod_lt t hn)]
    | succ b => simp [set_succ, dig_succ, join_div hn (Nat.mod_lt t hn), ih]

private theorem mask_bit (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h : t < N
      · have : t < N + 1 := by omega
        have : ¬ N = t := by omega
        simp_all
      · by_cases he : N = t
        · subst t; simp_all
        · have : ¬ t < N + 1 := by omega
          simp_all [show ¬ t ≤ N by omega, show ¬ t < N by omega]
    · rw [ih]
      by_cases h : t < N
      · have : t < N + 1 := by omega
        simp_all
      · by_cases he : N = t
        · subst t; simp_all
        · have : ¬ t < N + 1 := by omega
          simp_all [show ¬ t ≤ N by omega, show ¬ t < N by omega]

private theorem mask_congr {N : ℕ} {p q : ℕ → Bool}
    (h : ∀ t, t < N → p t = q t) : maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < N
  · simp [mask_bit, ht, h t ht]
  · simp [mask_bit, ht]

private theorem mask_and (N : ℕ) (p q : ℕ → Bool) :
    maskOf N p &&& maskOf N q = maskOf N (fun t => p t && q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, mask_bit, mask_bit, mask_bit]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

private theorem mask_or (N : ℕ) (p q : ℕ → Bool) :
    maskOf N p ||| maskOf N q = maskOf N (fun t => p t || q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_or, mask_bit, mask_bit, mask_bit]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

private theorem mask_not (N : ℕ) (p : ℕ → Bool) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, mask_bit, mask_bit]
  cases decide (t < N) <;> cases p t <;> rfl

private theorem mask_ex {n r a : ℕ} (hn : 0 < n) (ha : a < r) (p : ℕ → Bool) :
    maskOf (n ^ r) (fun t => (List.range n).any (fun v =>
      (maskOf (n ^ r) p).testBit (setDig n t (a + 1) v))) =
    maskOf (n ^ r) (fun t => (List.range n).any (fun v => p (setDig n t (a + 1) v))) := by
  apply mask_congr
  intro t ht
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor <;> rintro ⟨v, hv, hp⟩ <;> refine ⟨v, hv, ?_⟩ <;>
    simpa [mask_bit, set_lt hn ht ha hv] using hp

private def grow (n r m : ℕ) (prv cur : List ℕ) (rules : List Rule) : List ℕ :=
  rules.foldl (fun w rl => w ++ [evalRule n r m prv w rl]) cur

private theorem grow_length (n r m : ℕ) (prv cur : List ℕ) (rules : List Rule) :
    (grow n r m prv cur rules).length = cur.length + rules.length := by
  induction rules generalizing cur with
  | nil => simp [grow]
  | cons rl rs ih =>
    change (grow n r m prv (cur ++ [evalRule n r m prv cur rl]) rs).length = _
    rw [ih]
    simp
    omega

private theorem grow_get (n r m : ℕ) (prv cur : List ℕ) (rules : List Rule)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ cur.length) :
    getRel (grow n r m prv cur rules) i = getRel cur i := by
  induction rules generalizing cur with
  | nil => rfl
  | cons rl rs ih =>
    change getRel (grow n r m prv (cur ++ [evalRule n r m prv cur rl]) rs) i = _
    rw [ih _ (by simp; omega)]
    simp only [getRel, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega :
      i - 1 < cur.length)]

private theorem grow_append (n r m : ℕ) (prv cur : List ℕ) (A B : List Rule) :
    grow n r m prv cur (A ++ B) = grow n r m prv (grow n r m prv cur A) B := by
  simp only [grow, List.foldl_append]

private theorem grow_last (n r m : ℕ) (prv cur : List ℕ) (rl : Rule) :
    getRel (grow n r m prv cur [rl]) (cur.length + 1) = evalRule n r m prv cur rl := by
  simp [grow, getRel, List.getD_eq_getElem?_getD]

private theorem wf_append (r cap k : ℕ) (A B : List Rule) :
    wfAux r cap true k (A ++ B) =
      (wfAux r cap true k A && wfAux r cap true (k + A.length) B) := by
  induction A generalizing k with
  | nil => simp [wfAux]
  | cons rl rs ih =>
    simp only [List.cons_append, wfAux, ih, List.length_cons, Bool.and_assoc]
    rw [show k + (rs.length + 1) = k + 1 + rs.length by omega]

private inductive Fm where
  | rel (i : ℕ)
  | E (a b : ℕ)
  | eq (a b : ℕ)
  | lt (a b : ℕ)
  | both (p q : Fm)
  | either (p q : Fm)
  | neg (p : Fm)
  | ex (a : ℕ) (p : Fm)

private def size : Fm → ℕ
  | .rel _ | .E _ _ | .eq _ _ | .lt _ _ => 1
  | .both p q | .either p q => size p + size q + 1
  | .neg p | .ex _ p => size p + 1

private theorem size_pos (f : Fm) : 1 ≤ size f := by
  cases f <;> simp [size]

private def rules (k : ℕ) : Fm → List Rule
  | .rel i => [.and i i]
  | .E a b => [.E (a + 1) (b + 1)]
  | .eq a b => [.eq (a + 1) (b + 1)]
  | .lt a b => [.lt (a + 1) (b + 1)]
  | .both p q =>
    rules k p ++ rules (k + size p) q ++ [.and (k + size p) (k + size p + size q)]
  | .either p q =>
    rules k p ++ rules (k + size p) q ++ [.or (k + size p) (k + size p + size q)]
  | .neg p => rules k p ++ [.not (k + size p)]
  | .ex a p => rules k p ++ [.ex (a + 1) (k + size p)]

private def valid (r K : ℕ) : Fm → Prop
  | .rel i => 1 ≤ i ∧ i ≤ K
  | .E a b | .eq a b | .lt a b => a < r ∧ b < r
  | .both p q | .either p q => valid r K p ∧ valid r K q
  | .neg p => valid r K p
  | .ex a p => a < r ∧ valid r K p

private def truth (n m : ℕ) (σ : ℕ → ℕ → Bool) : Fm → ℕ → Bool
  | .rel i, t => σ i t
  | .E a b, t => adj m (dig n t (a + 1)) (dig n t (b + 1))
  | .eq a b, t => decide (dig n t (a + 1) = dig n t (b + 1))
  | .lt a b, t => decide (dig n t (a + 1) < dig n t (b + 1))
  | .both p q, t => truth n m σ p t && truth n m σ q t
  | .either p q, t => truth n m σ p t || truth n m σ q t
  | .neg p, t => !truth n m σ p t
  | .ex a p, t => (List.range n).any (fun v => truth n m σ p (setDig n t (a + 1) v))

private theorem rules_length (f : Fm) (k : ℕ) : (rules k f).length = size f := by
  induction f generalizing k <;> simp_all [rules, size, Nat.add_assoc]

private theorem rules_wf (f : Fm) {r D K k : ℕ} (hk : K ≤ k)
    (h : valid r K f) : wfAux r D true k (rules k f) = true := by
  induction f generalizing k with
  | rel i =>
    rcases h with ⟨h1, h2⟩
    simp [rules, wfAux, h1, show i ≤ k by omega]
  | E a b | eq a b | lt a b =>
    rcases h with ⟨ha, hb⟩
    simp [rules, wfAux, show a + 1 ≤ r by omega, show b + 1 ≤ r by omega]
  | both p q hp hq | either p q hp hq =>
    rcases h with ⟨vp, vq⟩
    have h1 := size_pos p
    have h2 := size_pos q
    simp [rules, wf_append, rules_length, hp hk vp, hq (by omega : K ≤ k + size p) vq, wfAux,
      Nat.add_assoc]
    omega
  | neg p hp =>
    have h1 := size_pos p
    simp [rules, wf_append, rules_length, hp hk h, wfAux]
    omega
  | ex a p hp =>
    rcases h with ⟨ha, hp'⟩
    have h1 := size_pos p
    simp [rules, wf_append, rules_length, hp hk hp', wfAux, show a + 1 ≤ r by omega]
    omega

private theorem rules_eval (f : Fm) {n r m K : ℕ} {prv cur : List ℕ} {σ : ℕ → ℕ → Bool}
    (hn : 0 < n) (hK : K ≤ cur.length) (h : valid r K f)
    (hσ : ∀ i, 1 ≤ i → i ≤ K → getRel cur i = maskOf (n ^ r) (σ i)) :
    getRel (grow n r m prv cur (rules cur.length f)) (cur.length + size f) =
      maskOf (n ^ r) (truth n m σ f) := by
  induction f generalizing cur with
  | rel i =>
    rcases h with ⟨h1, h2⟩
    simp only [rules, size, grow_last, evalRule, truth]
    rw [hσ i h1 h2, mask_and]
    exact mask_congr fun t _ => Bool.and_self _
  | E a b =>
    simp only [rules, size, grow_last, evalRule, truth]
  | eq a b =>
    simp only [rules, size, grow_last, evalRule, truth]
    apply mask_congr
    intro t ht
    apply Bool.eq_iff_iff.mpr
    simp
  | lt a b =>
    simp only [rules, size, grow_last, evalRule, truth]
  | both p q hp hq | either p q hp hq =>
    rcases h with ⟨vp, vq⟩
    let left := grow n r m prv cur (rules cur.length p)
    have hlen : left.length = cur.length + size p := by simp [left, grow_length, rules_length]
    have hσ' : ∀ i, 1 ≤ i → i ≤ K → getRel left i = maskOf (n ^ r) (σ i) := fun i h1 h2 =>
      (grow_get n r m prv cur (rules cur.length p) h1 (by omega)).trans (hσ i h1 h2)
    have hleft := hp hK vp hσ
    have hright := hq (by omega : K ≤ left.length) vq hσ'
    let right := grow n r m prv left (rules left.length q)
    change getRel right (left.length + size q) = _ at hright
    have hrlen : right.length = cur.length + size p + size q := by
      simp [right, grow_length, rules_length, hlen]
    have preserve : getRel right (cur.length + size p) = maskOf (n ^ r) (truth n m σ p) := by
      rw [grow_get n r m prv left (rules left.length q) (by have := size_pos p; omega)
        (by omega)]
      exact hleft
    simp only [rules, grow_append, truth]
    rw [← hlen]
    change getRel (grow n r m prv right [_]) _ = _
    have hs : cur.length + (size p + size q + 1) = right.length + 1 := by omega
    first
      | (simp only [size]; rw [hs, grow_last])
    simp only [evalRule]
    rw [show left.length + size q = cur.length + size p + size q by omega] at hright
    rw [show cur.length + size p = left.length by omega] at preserve
    first
      | (rw [preserve, show left.length + size q = cur.length + size p + size q by omega,
          hright, mask_and])
      | (rw [preserve, show left.length + size q = cur.length + size p + size q by omega,
          hright, mask_or])
  | neg p hp | ex a p hp =>
    have vp : valid r K p := by first | exact h | exact h.2
    let left := grow n r m prv cur (rules cur.length p)
    have hlen : left.length = cur.length + size p := by simp [left, grow_length, rules_length]
    have hleft := hp hK vp hσ
    change getRel left (cur.length + size p) = _ at hleft
    simp only [rules, grow_append, truth]
    change getRel (grow n r m prv left [_]) _ = _
    have hs : cur.length + (size p + 1) = left.length + 1 := by omega
    simp only [size]
    rw [hs, grow_last]
    simp only [evalRule]
    rw [hleft]
    first | exact mask_not _ _ | exact mask_ex hn h.1 _

private def value (n : ℕ) (f : ℕ → ℕ) (d : ℕ) : ℕ :=
  (List.range d).foldl (fun acc j => acc * n + (n - 1 - f j)) 0

private theorem value_succ (n : ℕ) (f : ℕ → ℕ) (d : ℕ) :
    value n f (d + 1) = (n - 1 - f d) + n * value n f d := by
  rw [value, List.range_succ, List.foldl_append]
  simp [value, Nat.mul_comm, Nat.add_comm]

private theorem value_congr {n d : ℕ} {f g : ℕ → ℕ} (h : ∀ j < d, f j = g j) :
    value n f d = value n g d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [value_succ, value_succ, h d (by omega), ih (fun j hj => h j (by omega))]

private theorem value_lt {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ) (d : ℕ) :
    value n f d < n ^ d := by
  induction d with
  | zero => simp [value]
  | succ d ih =>
    rw [value_succ, pow_succ']
    exact join_lt (by omega) ih

private theorem value_exists {n : ℕ} (hn : 0 < n) (d k : ℕ) (hk : k < n ^ d) :
    ∃ f : ℕ → ℕ, (∀ j < d, f j < n) ∧ value n f d = k := by
  induction d generalizing k with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hk
    subst k
    exact ⟨fun _ => 0, by omega, rfl⟩
  | succ d ih =>
    have hq : k / n < n ^ d := (Nat.div_lt_iff_lt_mul hn).2 (by simpa [pow_succ] using hk)
    obtain ⟨f, hf, hval⟩ := ih (k / n) hq
    let g (j : ℕ) := if j = d then n - 1 - k % n else f j
    refine ⟨g, ?_, ?_⟩
    · intro j hj
      by_cases hjd : j = d
      · simp [g, hjd, show n - 1 - k % n < n by omega]
      · simpa [g, hjd] using hf j (by omega)
    · have hfg : value n g d = value n f d :=
        value_congr fun j hj => by simp [g, show j ≠ d by omega]
      have hmod := Nat.mod_lt k hn
      have hd : n - 1 - (n - 1 - k % n) = k % n := by omega
      rw [value_succ, hfg, hval, show g d = n - 1 - k % n by simp [g], hd, Nat.mod_add_div]

private theorem join_eq {n a b x y : ℕ} (hn : 0 < n) (ha : a < n) (hb : b < n) :
    a + n * x = b + n * y ↔ a = b ∧ x = y := by
  constructor
  · intro h
    exact ⟨by simpa only [join_mod ha, join_mod hb] using congrArg (· % n) h,
      by simpa only [join_div hn ha, join_div hn hb] using congrArg (· / n) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem join_next {n a b x y : ℕ} (hn : 0 < n) (ha : a < n) (hb : b < n) :
    (a + n * x) + 1 = b + n * y ↔
      (x = y ∧ a + 1 = b) ∨ (x + 1 = y ∧ a + 1 = n ∧ b = 0) := by
  by_cases h : a + 1 < n
  · rw [show (a + n * x) + 1 = (a + 1) + n * x by omega, join_eq hn h hb]
    omega
  · have he : a + 1 = n := by omega
    have hj : (a + n * x) + 1 = 0 + n * (x + 1) := by rw [Nat.mul_succ]; omega
    rw [hj, join_eq hn hn hb]
    omega

private def numberAt (n t offset d : ℕ) : ℕ := value n (fun j => dig n t (offset + j + 1)) d

private theorem number_step (n t offset d : ℕ) :
    numberAt n t offset (d + 1) =
      (n - 1 - dig n t (offset + d + 1)) + n * numberAt n t offset d :=
  value_succ n _ d

private theorem digit_lt {n : ℕ} (hn : 0 < n) (t a : ℕ) : dig n t a < n := Nat.mod_lt _ hn

private def same (offset : ℕ) : ℕ → Fm
  | 0 => .eq 0 0
  | 1 => .eq 0 offset
  | k + 2 => .both (same offset (k + 1)) (.eq (k + 1) (offset + k + 1))

private theorem same_valid {offset d r K : ℕ} (hr : offset + d < r) : valid r K (same offset d) := by
  induction d with
  | zero => exact ⟨by omega, by omega⟩
  | succ d ih =>
    cases d with
    | zero => exact ⟨by omega, by omega⟩
    | succ d => exact ⟨ih (by omega), by simp [valid]; omega⟩

private theorem same_truth {n : ℕ} (hn : 0 < n) (m : ℕ) (σ : ℕ → ℕ → Bool) (t offset d : ℕ) :
    truth n m σ (same offset d) t = true ↔ numberAt n t 0 d = numberAt n t offset d := by
  induction d with
  | zero => simp [same, truth, numberAt, value]
  | succ d ih =>
    have ha := digit_lt hn t (d + 1)
    have hb := digit_lt hn t (offset + d + 1)
    have he := @join_eq n (n - 1 - dig n t (d + 1))
      (n - 1 - dig n t (offset + d + 1)) (numberAt n t 0 d) (numberAt n t offset d)
      hn (by omega) (by omega)
    simp only [number_step, Nat.zero_add, he]
    have hbe : n - 1 - dig n t (d + 1) = n - 1 - dig n t (offset + d + 1) ↔
        dig n t (d + 1) = dig n t (offset + d + 1) := by omega
    rw [hbe, ← ih]
    cases d with
    | zero => simp [same, truth]
    | succ d => simp [same, truth, Nat.add_assoc, and_comm]

private def digitNext (a b z : ℕ) : Fm :=
  .both (.lt b a) (.neg (.ex z (.both (.lt b z) (.lt z a))))

private def digitWrap (a b z : ℕ) : Fm :=
  .both (.neg (.ex z (.lt z a))) (.neg (.ex z (.lt b z)))

private theorem not_true (b : Bool) : (!b) = true ↔ b ≠ true := by cases b <;> decide

private theorem digitNext_truth {n a b z : ℕ} (hn : 0 < n) (ha : z ≠ a) (hb : z ≠ b)
    (m : ℕ) (σ : ℕ → ℕ → Bool) (t : ℕ) :
    truth n m σ (digitNext a b z) t = true ↔ dig n t (b + 1) + 1 = dig n t (a + 1) := by
  have hm : truth n m σ (.ex z (.both (.lt b z) (.lt z a))) t = true ↔
      ∃ v, v < n ∧ dig n t (b + 1) < v ∧ v < dig n t (a + 1) := by
    simp only [truth, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> rintro ⟨v, hv, h⟩ <;> refine ⟨v, hv, ?_⟩ <;>
      simpa [dig_set hn hv, ha, hb] using h
  change (decide (dig n t (b + 1) < dig n t (a + 1)) &&
    !truth n m σ (.ex z (.both (.lt b z) (.lt z a))) t) = true ↔ _
  have hno : (!truth n m σ (.ex z (.both (.lt b z) (.lt z a))) t) = true ↔
      ¬ ∃ v, v < n ∧ dig n t (b + 1) < v ∧ v < dig n t (a + 1) := by
    rw [not_true]
    exact not_congr hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, hno]
  have hnA := digit_lt hn t (a + 1)
  constructor
  · rintro ⟨hlt, hnone⟩
    by_contra he
    exact hnone ⟨dig n t (b + 1) + 1, by omega, by omega, by omega⟩
  · intro he
    exact ⟨by omega, fun ⟨v, _, _, _⟩ => by omega⟩

private theorem digitWrap_truth {n a b z : ℕ} (hn : 0 < n) (ha : z ≠ a) (hb : z ≠ b)
    (m : ℕ) (σ : ℕ → ℕ → Bool) (t : ℕ) :
    truth n m σ (digitWrap a b z) t = true ↔ dig n t (a + 1) = 0 ∧ dig n t (b + 1) + 1 = n := by
  have hmin : truth n m σ (.ex z (.lt z a)) t = true ↔
      ∃ v, v < n ∧ v < dig n t (a + 1) := by
    simp only [truth, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor <;> rintro ⟨v, hv, h⟩ <;> refine ⟨v, hv, ?_⟩ <;>
      simpa [dig_set hn hv, ha] using h
  have hmax : truth n m σ (.ex z (.lt b z)) t = true ↔
      ∃ v, v < n ∧ dig n t (b + 1) < v := by
    simp only [truth, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor <;> rintro ⟨v, hv, h⟩ <;> refine ⟨v, hv, ?_⟩ <;>
      simpa [dig_set hn hv, hb] using h
  change (!truth n m σ (.ex z (.lt z a)) t && !truth n m σ (.ex z (.lt b z)) t) = true ↔ _
  have hlo' : (!truth n m σ (.ex z (.lt z a)) t) = true ↔
      ¬ ∃ v, v < n ∧ v < dig n t (a + 1) := by
    rw [not_true]
    exact not_congr hmin
  have hhi' : (!truth n m σ (.ex z (.lt b z)) t) = true ↔
      ¬ ∃ v, v < n ∧ dig n t (b + 1) < v := by
    rw [not_true]
    exact not_congr hmax
  simp only [Bool.and_eq_true, hlo', hhi']
  have hnB := digit_lt hn t (b + 1)
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨by by_contra he; exact hlo ⟨0, hn, by omega⟩,
      by by_contra he; exact hhi ⟨dig n t (b + 1) + 1, by omega, by omega⟩⟩
  · rintro ⟨he, he'⟩
    exact ⟨fun ⟨v, _, _⟩ => by omega, fun ⟨v, _, _⟩ => by omega⟩

private def successor (offset : ℕ) : ℕ → Fm
  | 0 => digitNext 0 offset (2 * offset)
  | k + 1 => .either
    (.both (same offset (k + 1)) (digitNext (k + 1) (offset + k + 1) (2 * offset)))
    (.both (successor offset k) (digitWrap (k + 1) (offset + k + 1) (2 * offset)))

private theorem successor_valid {offset k r K : ℕ} (hk : k < offset) (hr : 2 * offset < r) :
    valid r K (successor offset k) := by
  induction k with
  | zero => simp [successor, digitNext, valid]; omega
  | succ k ih =>
    have hs : valid r K (same offset (k + 1)) := same_valid (by omega)
    simp [successor, digitNext, digitWrap, valid, hs, ih (by omega : k < offset)]
    omega

private theorem successor_truth {n offset k : ℕ} (hn : 0 < n) (hk : k < offset)
    (m : ℕ) (σ : ℕ → ℕ → Bool) (t : ℕ) :
    truth n m σ (successor offset k) t = true ↔ numberAt n t 0 (k + 1) + 1 =
      numberAt n t offset (k + 1) := by
  induction k with
  | zero =>
    rw [successor, digitNext_truth hn (by omega) (by omega)]
    have ha := digit_lt hn t 1
    have hb := digit_lt hn t (offset + 1)
    simp [numberAt, value, List.range_succ]
    omega
  | succ k ih =>
    have hi := ih (by omega : k < offset)
    have he := same_truth hn m σ t offset (k + 1)
    have ha := digit_lt hn t (k + 1 + 1)
    have hb := digit_lt hn t (offset + k + 1 + 1)
    have hs := digitNext_truth (a := k + 1) (b := offset + k + 1) (z := 2 * offset)
      hn (by omega) (by omega) m σ t
    have hw := digitWrap_truth (a := k + 1) (b := offset + k + 1) (z := 2 * offset)
      hn (by omega) (by omega) m σ t
    have hjoin := @join_next n (n - 1 - dig n t (k + 1 + 1))
      (n - 1 - dig n t (offset + k + 1 + 1)) (numberAt n t 0 (k + 1))
      (numberAt n t offset (k + 1)) hn (by omega) (by omega)
    simp only [successor, truth, Bool.or_eq_true, Bool.and_eq_true, he, hi, hs, hw]
    rw [number_step n t 0 (k + 1), number_step n t offset (k + 1)]
    simp only [Nat.zero_add, show offset + (k + 1) + 1 = offset + k + 1 + 1 by omega]
    rw [hjoin]
    omega

private def close (offset : ℕ) (f : Fm) : ℕ → Fm
  | 0 => f
  | k + 1 => .ex (offset + k) (close offset f k)

private theorem close_valid {offset k r K : ℕ} {f : Fm} (h : offset + k ≤ r) (hf : valid r K f) :
    valid r K (close offset f k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact ⟨by omega, ih (by omega)⟩

private def preserves (n offset k s t : ℕ) : Prop :=
  ∀ j, j < offset ∨ offset + k ≤ j → dig n s (j + 1) = dig n t (j + 1)

private theorem digits_ext {n r s t : ℕ} (hn : 0 < n) (hs : s < n ^ r) (ht : t < n ^ r)
    (h : ∀ j < r, dig n s (j + 1) = dig n t (j + 1)) : s = t := by
  induction r generalizing s t with
  | zero => simp only [pow_zero, Nat.lt_one_iff] at hs ht; omega
  | succ r ih =>
    have hs' : s / n < n ^ r := (Nat.div_lt_iff_lt_mul hn).2 (by simpa [pow_succ] using hs)
    have ht' : t / n < n ^ r := (Nat.div_lt_iff_lt_mul hn).2 (by simpa [pow_succ] using ht)
    have hq : s / n = t / n := ih hs' ht' fun j hj => by
      rw [← dig_succ, ← dig_succ]
      exact h (j + 1) (by omega)
    have hm : s % n = t % n := by simpa [dig_first] using h 0 (by omega)
    calc
      s = s % n + n * (s / n) := (Nat.mod_add_div s n).symm
      _ = t % n + n * (t / n) := by rw [hm, hq]
      _ = t := Nat.mod_add_div t n

private theorem close_truth {n r t offset k : ℕ} (hn : 0 < n) (ht : t < n ^ r)
    (hr : offset + k ≤ r) (m : ℕ) (σ : ℕ → ℕ → Bool) (f : Fm) :
    truth n m σ (close offset f k) t = true ↔
      ∃ s, s < n ^ r ∧ preserves n offset k s t ∧ truth n m σ f s = true := by
  induction k generalizing t with
  | zero =>
    constructor
    · intro h
      exact ⟨t, ht, fun _ _ => rfl, h⟩
    · rintro ⟨s, hs, h, htrue⟩
      have he := digits_ext hn hs ht (fun j _ => h j (by omega))
      simpa [close, he] using htrue
  | succ k ih =>
    have hk : offset + k < r := by omega
    simp only [close, truth, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨v, hv, htrue⟩
      obtain ⟨s, hs, hsame, hf⟩ :=
        (ih (set_lt hn ht hk hv) (by omega)).mp htrue
      refine ⟨s, hs, ?_, hf⟩
      intro j hj
      rw [hsame j (by omega), dig_set hn hv, ite_eq_right (by omega)]
    · rintro ⟨s, hs, hsame, hf⟩
      let v := dig n s (offset + k + 1)
      have hv : v < n := digit_lt hn s _
      refine ⟨v, hv, (ih (set_lt hn ht hk hv) (by omega)).mpr ⟨s, hs, ?_, hf⟩⟩
      intro j hj
      rw [dig_set hn hv]
      split
      · rename_i h
        rw [← h]
      · exact hsame j (by omega)

private theorem fill_digits {n r t offset k : ℕ} (hn : 0 < n) (ht : t < n ^ r)
    (hr : offset + k ≤ r) (f : ℕ → ℕ) (hf : ∀ j < k, f j < n) :
    ∃ s, s < n ^ r ∧ preserves n offset k s t ∧ ∀ j < k, dig n s (offset + j + 1) = f j := by
  induction k with
  | zero => exact ⟨t, ht, fun _ _ => rfl, by omega⟩
  | succ k ih =>
    obtain ⟨s, hs, hsame, hsDigits⟩ := ih (by omega) (fun j hj => hf j (by omega))
    have hv := hf k (by omega)
    refine ⟨setDig n s (offset + k + 1) (f k), set_lt hn hs (by omega) hv, ?_, ?_⟩
    · intro j hj
      rw [dig_set hn hv, ite_eq_right (by omega), hsame j (by omega)]
    · intro j hj
      rw [dig_set hn hv]
      split
      · rename_i he
        rw [show j = k by omega]
      · exact hsDigits j (by omega)

private theorem numberAt_lt {n : ℕ} (hn : 0 < n) (t offset d : ℕ) : numberAt n t offset d < n ^ d :=
  value_lt hn _ d

private theorem closeA_truth {n r t d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (ht : t < n ^ r)
    (hr : 2 * d ≤ r) (f : Fm) (g : ℕ → ℕ → Bool)
    (hf : ∀ s, s < n ^ r → truth n m σ f s = g (numberAt n s 0 d) (numberAt n s d d)) :
    truth n m σ (close 0 f d) t = true ↔ ∃ x, x < n ^ d ∧ g x (numberAt n t d d) = true := by
  rw [close_truth hn ht (by omega : 0 + d ≤ r)]
  constructor
  · rintro ⟨s, hs, hpre, htr⟩
    have hB : numberAt n s d d = numberAt n t d d :=
      value_congr fun j _ => hpre (d + j) (Or.inr (by omega))
    rw [hf s hs, hB] at htr
    exact ⟨_, value_lt hn _ _, htr⟩
  · rintro ⟨x, hx, hg⟩
    obtain ⟨f', hf', he⟩ := value_exists hn d x hx
    obtain ⟨s, hs, hpre, hdig⟩ := fill_digits (offset := 0) hn ht (by omega) f' hf'
    have hA : numberAt n s 0 d = x := by
      rw [← he]; exact value_congr fun j hj => hdig j hj
    have hB : numberAt n s d d = numberAt n t d d :=
      value_congr fun j _ => hpre (d + j) (Or.inr (by omega))
    exact ⟨s, hs, hpre, by rw [hf s hs, hA, hB]; exact hg⟩

private theorem closeB_truth {n r t d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (ht : t < n ^ r)
    (hr : 2 * d ≤ r) (f : Fm) (g : ℕ → ℕ → Bool)
    (hf : ∀ s, s < n ^ r → truth n m σ f s = g (numberAt n s 0 d) (numberAt n s d d)) :
    truth n m σ (close d f d) t = true ↔ ∃ y, y < n ^ d ∧ g (numberAt n t 0 d) y = true := by
  rw [close_truth hn ht (by omega : d + d ≤ r)]
  constructor
  · rintro ⟨s, hs, hpre, htr⟩
    have hA : numberAt n s 0 d = numberAt n t 0 d :=
      value_congr fun j hj => hpre (0 + j) (Or.inl (by omega))
    rw [hf s hs, hA] at htr
    exact ⟨_, value_lt hn _ _, htr⟩
  · rintro ⟨y, hy, hg⟩
    obtain ⟨f', hf', he⟩ := value_exists hn d y hy
    obtain ⟨s, hs, hpre, hdig⟩ := fill_digits (offset := d) hn ht (by omega) f' hf'
    have hB : numberAt n s d d = y := by
      rw [← he]; exact value_congr fun j hj => hdig j hj
    have hA : numberAt n s 0 d = numberAt n t 0 d :=
      value_congr fun j hj => hpre (0 + j) (Or.inl (by omega))
    exact ⟨s, hs, hpre, by rw [hf s hs, hA, hB]; exact hg⟩

private theorem same_dec {n m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (d s : ℕ) :
    truth n m σ (same d d) s = decide (numberAt n s 0 d = numberAt n s d d) := by
  apply Bool.eq_iff_iff.mpr
  rw [same_truth hn m σ s d d]
  simp

private theorem succ_dec {n m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) {d : ℕ} (hd : 1 ≤ d) (s : ℕ) :
    truth n m σ (successor d (d - 1)) s = decide (numberAt n s 0 d + 1 = numberAt n s d d) := by
  apply Bool.eq_iff_iff.mpr
  rw [successor_truth hn (by omega) m σ s, show d - 1 + 1 = d by omega]
  simp

private def copyAB (d : ℕ) (φ : Fm) : Fm := close 0 (.both φ (same d d)) d

private def shiftP (d : ℕ) (φ : Fm) : Fm := close d (.both (copyAB d φ) (successor d (d - 1))) d

private def shiftM (d : ℕ) (φ : Fm) : Fm :=
  close d (.both (same d d) (close 0 (.both φ (successor d (d - 1))) d)) d

private theorem copyAB_truth {n r t d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (ht : t < n ^ r)
    (hr : 2 * d ≤ r) (φ : Fm) (p : ℕ → Bool)
    (hφ : ∀ s, s < n ^ r → truth n m σ φ s = p (numberAt n s 0 d)) :
    truth n m σ (copyAB d φ) t = p (numberAt n t d d) := by
  apply Bool.eq_iff_iff.mpr
  unfold copyAB
  rw [closeA_truth hn ht hr _ (fun x y => p x && decide (x = y))
    (fun s hs => by simp only [truth, hφ s hs, same_dec hn])]
  constructor
  · rintro ⟨x, _, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [← h.2]; exact h.1
  · intro h
    exact ⟨numberAt n t d d, numberAt_lt hn t d d, by simp [h]⟩

private theorem shiftP_truth {n r t d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (ht : t < n ^ r)
    (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (φ : Fm) (p : ℕ → Bool)
    (hφ : ∀ s, s < n ^ r → truth n m σ φ s = p (numberAt n s 0 d)) :
    truth n m σ (shiftP d φ) t =
      (decide (numberAt n t 0 d + 1 < n ^ d) && p (numberAt n t 0 d + 1)) := by
  apply Bool.eq_iff_iff.mpr
  unfold shiftP
  rw [closeB_truth hn ht (by omega) _ (fun x y => p y && decide (x + 1 = y))
    (fun s hs => by simp only [truth, copyAB_truth hn hs (by omega) φ p hφ, succ_dec hn hd])]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, hp, he⟩
    subst he
    exact ⟨hy, hp⟩
  · rintro ⟨hy, hp⟩
    exact ⟨_, hy, hp, rfl⟩

private theorem predB_truth {n r s d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (hs : s < n ^ r)
    (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (φ : Fm) (p : ℕ → Bool)
    (hφ : ∀ s, s < n ^ r → truth n m σ φ s = p (numberAt n s 0 d)) :
    truth n m σ (close 0 (.both φ (successor d (d - 1))) d) s =
      (decide (1 ≤ numberAt n s d d) && p (numberAt n s d d - 1)) := by
  apply Bool.eq_iff_iff.mpr
  rw [closeA_truth hn hs (by omega) _ (fun x y => p x && decide (x + 1 = y))
    (fun u hu => by simp only [truth, hφ u hu, succ_dec hn hd])]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, _, hp, he⟩
    refine ⟨by omega, ?_⟩
    rw [← he, Nat.add_sub_cancel]
    exact hp
  · rintro ⟨h1, hp⟩
    have hB := numberAt_lt hn s d d
    exact ⟨numberAt n s d d - 1, by omega, hp, by omega⟩

private theorem shiftM_truth {n r t d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (ht : t < n ^ r)
    (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (φ : Fm) (p : ℕ → Bool)
    (hφ : ∀ s, s < n ^ r → truth n m σ φ s = p (numberAt n s 0 d)) :
    truth n m σ (shiftM d φ) t =
      (decide (1 ≤ numberAt n t 0 d) && p (numberAt n t 0 d - 1)) := by
  apply Bool.eq_iff_iff.mpr
  unfold shiftM
  rw [closeB_truth hn ht (by omega) _
    (fun x y => decide (x = y) && (decide (1 ≤ y) && p (y - 1)))
    (fun s hs => by simp only [truth, same_dec hn, predB_truth hn hs hd hr φ p hφ])]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨y, _, he, h1, hp⟩
    subst he
    exact ⟨h1, hp⟩
  · rintro ⟨h1, hp⟩
    exact ⟨_, numberAt_lt hn _ _ _, rfl, h1, hp⟩

private def shiftPn (d : ℕ) (φ : Fm) : ℕ → Fm
  | 0 => φ
  | o + 1 => shiftP d (shiftPn d φ o)

private def shiftMn (d : ℕ) (φ : Fm) : ℕ → Fm
  | 0 => φ
  | o + 1 => shiftM d (shiftMn d φ o)

private theorem shiftPn_truth {n r d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n)
    (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (φ : Fm) (p : ℕ → Bool)
    (hφ : ∀ s, s < n ^ r → truth n m σ φ s = p (numberAt n s 0 d)) :
    ∀ o s, s < n ^ r → truth n m σ (shiftPn d φ o) s =
      (decide (numberAt n s 0 d + o < n ^ d) && p (numberAt n s 0 d + o)) := by
  intro o
  induction o with
  | zero =>
    intro s hs
    simp [shiftPn, hφ s hs, numberAt_lt hn s 0 d]
  | succ o ih =>
    intro s hs
    rw [shiftPn, shiftP_truth hn hs hd hr _ (fun x => decide (x + o < n ^ d) && p (x + o)) ih]
    rw [show numberAt n s 0 d + 1 + o = numberAt n s 0 d + (o + 1) by omega]
    by_cases h : numberAt n s 0 d + (o + 1) < n ^ d
    · simp [h, show numberAt n s 0 d + 1 < n ^ d by omega]
    · simp [h]

private theorem shiftMn_truth {n r d m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n)
    (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (φ : Fm) (p : ℕ → Bool)
    (hφ : ∀ s, s < n ^ r → truth n m σ φ s = p (numberAt n s 0 d)) :
    ∀ o s, s < n ^ r → truth n m σ (shiftMn d φ o) s =
      (decide (o ≤ numberAt n s 0 d) && p (numberAt n s 0 d - o)) := by
  intro o
  induction o with
  | zero =>
    intro s hs
    simp [shiftMn, hφ s hs]
  | succ o ih =>
    intro s hs
    rw [shiftMn, shiftM_truth hn hs hd hr _ (fun x => decide (o ≤ x) && p (x - o)) ih]
    rw [show numberAt n s 0 d - 1 - o = numberAt n s 0 d - (o + 1) by omega]
    by_cases h : o + 1 ≤ numberAt n s 0 d
    · simp [h, show 1 ≤ numberAt n s 0 d by omega, show o ≤ numberAt n s 0 d - 1 by omega]
    · by_cases h1 : 1 ≤ numberAt n s 0 d
      · simp [h, h1, show ¬ o ≤ numberAt n s 0 d - 1 by omega]
      · simp [h, h1]

private theorem copyAB_valid {d r K : ℕ} {φ : Fm} (hr : 2 * d + 1 ≤ r) (h : valid r K φ) :
    valid r K (copyAB d φ) :=
  close_valid (by omega) ⟨h, same_valid (by omega)⟩

private theorem shiftP_valid {d r K : ℕ} {φ : Fm} (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r)
    (h : valid r K φ) : valid r K (shiftP d φ) :=
  close_valid (by omega) ⟨copyAB_valid hr h, successor_valid (by omega) (by omega)⟩

private theorem shiftM_valid {d r K : ℕ} {φ : Fm} (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r)
    (h : valid r K φ) : valid r K (shiftM d φ) :=
  close_valid (by omega) ⟨same_valid (by omega),
    close_valid (by omega) ⟨h, successor_valid (by omega) (by omega)⟩⟩

private theorem shiftPn_valid {d r K : ℕ} {φ : Fm} (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r)
    (h : valid r K φ) : ∀ o, valid r K (shiftPn d φ o)
  | 0 => h
  | o + 1 => shiftP_valid hd hr (shiftPn_valid hd hr h o)

private theorem shiftMn_valid {d r K : ℕ} {φ : Fm} (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r)
    (h : valid r K φ) : ∀ o, valid r K (shiftMn d φ o)
  | 0 => h
  | o + 1 => shiftM_valid hd hr (shiftMn_valid hd hr h o)

private def TT : Fm := .eq 0 0
private def FF : Fm := .neg (.eq 0 0)

private theorem TT_truth {n m : ℕ} {σ : ℕ → ℕ → Bool} (t : ℕ) : truth n m σ TT t = true := by
  simp [TT, truth]

private theorem FF_truth {n m : ℕ} {σ : ℕ → ℕ → Bool} (t : ℕ) : truth n m σ FF t = false := by
  simp [FF, truth]

private def boolFn : ℕ → ((ℕ → Bool) → Bool) → (ℕ → Fm) → Fm
  | 0, f, _ => if f (fun _ => false) then TT else FF
  | N + 1, f, x =>
    .either (.both (x N) (boolFn N (fun v => f (Function.update v N true)) x))
      (.both (.neg (x N)) (boolFn N (fun v => f (Function.update v N false)) x))

private theorem boolFn_truth {n m : ℕ} {σ : ℕ → ℕ → Bool} (x : ℕ → Fm) (t : ℕ) :
    ∀ (N : ℕ) (f : (ℕ → Bool) → Bool), truth n m σ (boolFn N f x) t =
      f (fun i => if i < N then truth n m σ (x i) t else false)
  | 0, f => by
    have h0 : (fun i : ℕ => if i < 0 then truth n m σ (x i) t else false) = fun _ => false := by
      funext i; simp
    rw [h0]
    unfold boolFn
    split
    · rename_i h; rw [TT_truth, h]
    · rename_i h; rw [FF_truth]; simpa using h
  | N + 1, f => by
    simp only [boolFn, truth, boolFn_truth x t N]
    have hupd (b : Bool) (hb : truth n m σ (x N) t = b) :
        Function.update (fun i => if i < N then truth n m σ (x i) t else false) N b =
          (fun i => if i < N + 1 then truth n m σ (x i) t else false) := by
      funext i
      rcases Nat.lt_trichotomy i N with h | h | h
      · simp [Function.update_of_ne (by omega : i ≠ N), h, show i < N + 1 by omega]
      · subst h; simp [hb]
      · simp [Function.update_of_ne (by omega : i ≠ N), show ¬ i < N by omega,
          show ¬ i < N + 1 by omega]
    cases hb : truth n m σ (x N) t
    · rw [← hupd false hb]; simp
    · rw [← hupd true hb]; simp

private theorem boolFn_valid {r K : ℕ} (hr : 1 ≤ r) (x : ℕ → Fm) :
    ∀ (N : ℕ) (f : (ℕ → Bool) → Bool), (∀ i, i < N → valid r K (x i)) → valid r K (boolFn N f x)
  | 0, f, _ => by
    unfold boolFn
    split <;> simp [TT, FF, valid] <;> omega
  | N + 1, f, h => by
    have hx := h N (by omega)
    have hr' : ∀ g, valid r K (boolFn N g x) := fun g =>
      boolFn_valid hr x N g (fun i hi => h i (by omega))
    exact ⟨⟨hx, hr' _⟩, ⟨hx, hr' _⟩⟩

private def sem (n d a : ℕ) (nf : Bool) (Fl : ℕ → Bool) (Cl : ℕ → ℕ → Bool) (i t : ℕ) : Bool :=
  if i = 1 then true else if i = 2 then nf else if i < 3 + a then Fl (i - 3)
  else Cl (numberAt n t 0 d) (i - 3 - a)

private def nbF (a d ρ j b : ℕ) : Fm :=
  if ρ ≤ j then shiftPn d (.rel (3 + a + b)) (j - ρ) else shiftMn d (.rel (3 + a + b)) (ρ - j)

private def nbT (N d ρ : ℕ) (Cl : ℕ → ℕ → Bool) (x j b : ℕ) : Bool :=
  decide (ρ ≤ x + j ∧ x + j < N ^ d + ρ) && Cl (x + j - ρ) b

private theorem nbF_truth {n r d a ρ m : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool}
    (hn : 0 < n) (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (j b t : ℕ) (ht : t < n ^ r) :
    truth n m (sem n d a nf Fl Cl) (nbF a d ρ j b) t = nbT n d ρ Cl (numberAt n t 0 d) j b := by
  have hφ : ∀ s, s < n ^ r → truth n m (sem n d a nf Fl Cl) (.rel (3 + a + b)) s =
      (fun x => Cl x b) (numberAt n s 0 d) := by
    intro s _
    simp only [truth, sem]
    rw [if_neg (show ¬ 3 + a + b = 1 by omega), if_neg (show ¬ 3 + a + b = 2 by omega), if_neg (show ¬ 3 + a + b < 3 + a by omega),
      show 3 + a + b - 3 - a = b by omega]
  have hlt := numberAt_lt hn t 0 d
  unfold nbF nbT
  split
  · rename_i h
    rw [shiftPn_truth hn hd hr _ (fun x => Cl x b) hφ _ t ht,
      show numberAt n t 0 d + (j - ρ) = numberAt n t 0 d + j - ρ by omega]
    congr 1
    exact decide_eq_decide.mpr (by constructor <;> intro <;> omega)
  · rename_i h
    rw [shiftMn_truth hn hd hr _ (fun x => Cl x b) hφ _ t ht,
      show numberAt n t 0 d - (ρ - j) = numberAt n t 0 d + j - ρ by omega]
    congr 1
    exact decide_eq_decide.mpr (by constructor <;> intro <;> omega)

private theorem nbF_valid {r d a c ρ : ℕ} (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (j b : ℕ)
    (hb : b < c) : valid r (a + c + 2) (nbF a d ρ j b) := by
  have hφ : valid r (a + c + 2) (.rel (3 + a + b)) := ⟨by omega, by omega⟩
  unfold nbF
  split
  · exact shiftPn_valid hd hr hφ _
  · exact shiftMn_valid hd hr hφ _

private theorem divmod_pair {c j b : ℕ} (hb : b < c) : (j * c + b) / c = j ∧ (j * c + b) % c = b := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < c), Nat.div_eq_of_lt hb,
      Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

private theorem pair_lt {M c j b : ℕ} (hj : j < M) (hb : b < c) : j * c + b < M * c := by
  have : (j + 1) * c ≤ M * c := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

private def probeF (a c d ρ : ℕ) (Pj : (ℕ → Bool) → Bool) : Fm :=
  close 0 (boolFn ((2 * ρ + 1) * c) Pj (fun x => nbF a d ρ (x / c) (x % c))) d

private theorem probeF_truth {n r d a c ρ m : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool}
    (hn : 0 < n) (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (Pj : (ℕ → Bool) → Bool) (t : ℕ)
    (ht : t < n ^ r) :
    truth n m (sem n d a nf Fl Cl) (probeF a c d ρ Pj) t =
      (List.range (n ^ d)).any (fun x => Pj (fun i => if i < (2 * ρ + 1) * c then
        nbT n d ρ Cl x (i / c) (i % c) else false)) := by
  apply Bool.eq_iff_iff.mpr
  unfold probeF
  rw [closeA_truth hn ht (by omega) _ (fun x _ => Pj (fun i => if i < (2 * ρ + 1) * c then
        nbT n d ρ Cl x (i / c) (i % c) else false))
    (fun s hs => by
      rw [boolFn_truth]
      congr 1
      funext i
      split
      · rw [nbF_truth hn hd hr _ _ s hs]
      · rfl)]
  simp only [List.any_eq_true, List.mem_range]

private theorem probeF_valid {r d a c ρ : ℕ} (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r)
    (Pj : (ℕ → Bool) → Bool) : valid r (a + c + 2) (probeF a c d ρ Pj) := by
  unfold probeF
  refine close_valid (by omega) (boolFn_valid (by omega) _ _ _ fun i hi => ?_)
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; simp at hi
    · exact h
  exact nbF_valid hd hr _ _ (Nat.mod_lt _ hc)

private def inrF (z : ℕ) : ℕ → Fm
  | 0 => TT
  | k + 1 => .both (inrF z k) (.neg (.ex z (.lt k z)))

private theorem isMax_truth {n m z k : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (hk : k < z) (t : ℕ) :
    truth n m σ (.neg (.ex z (.lt k z))) t = true ↔ dig n t (k + 1) = n - 1 := by
  have hd := digit_lt hn t (k + 1)
  have hset (v : ℕ) (hv : v < n) :
      decide (dig n (setDig n t (z + 1) v) (k + 1) < dig n (setDig n t (z + 1) v) (z + 1)) =
        decide (dig n t (k + 1) < v) := by
    rw [dig_set hn hv, dig_set hn hv, if_neg (show ¬ z = k by omega), if_pos rfl]
  simp only [truth, Bool.not_eq_true', List.any_eq_false, List.mem_range]
  constructor
  · intro h
    by_contra hne
    have := h (n - 1) (by omega)
    rw [hset (n - 1) (by omega)] at this
    simp at this
    omega
  · intro h v hv
    rw [hset v hv]
    simp
    omega

private theorem inrF_truth {n m z : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (t : ℕ) :
    ∀ k, k ≤ z → (truth n m σ (inrF z k) t = true ↔ ∀ j, j < k → dig n t (j + 1) = n - 1)
  | 0, _ => by simp [inrF, TT_truth]
  | k + 1, hk => by
    have ih := inrF_truth (σ := σ) (m := m) (z := z) hn t k (by omega)
    have hmax := isMax_truth (σ := σ) (m := m) hn (show k < z by omega) t
    change (truth n m σ (inrF z k) t && truth n m σ (.neg (.ex z (.lt k z))) t) = true ↔ _
    rw [Bool.and_eq_true, ih, hmax]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact h1 j h
      · subst h; exact h2
    · intro h
      exact ⟨fun j hj => h j (by omega), h k (by omega)⟩

private theorem inrF_valid {r K z : ℕ} (hz : z < r) : ∀ k, k ≤ z → valid r K (inrF z k)
  | 0, _ => by simp [inrF, TT, valid]; omega
  | k + 1, hk => ⟨inrF_valid hz k (by omega), hz, by omega, hz⟩

private theorem value_zero_iff {n : ℕ} (f : ℕ → ℕ) (hf : ∀ j, f j < n) :
    ∀ e, value n f e = 0 ↔ ∀ j, j < e → f j = n - 1
  | 0 => by simp [value]
  | e + 1 => by
    rw [value_succ, Nat.add_eq_zero_iff, Nat.mul_eq_zero, value_zero_iff f hf e]
    have hfe := hf e
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · omega
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · exact h2 j h
        · subst h; omega
    · intro h
      exact ⟨by have := h e (by omega); omega, Or.inr fun j hj => h j (by omega)⟩

private theorem init_arith {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ) (hf : ∀ j, f j < n) (e : ℕ) :
    (value n f (e + 1 + 1) < n * n ↔ value n f e = 0) ∧
    (value n f e = 0 → (n * n - 1 - value n f (e + 1 + 1)) / n = f e ∧
      (n * n - 1 - value n f (e + 1 + 1)) % n = f (e + 1)) := by
  rw [value_succ, value_succ]
  have h0 := hf e
  have h1 := hf (e + 1)
  generalize value n f e = V
  generalize hA : n - 1 - f (e + 1) = A
  generalize hB : n - 1 - f e = B
  have hAn : A < n := by omega
  have hBn : B + 1 ≤ n := by omega
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · by_contra hV
    have hV1 : 1 ≤ V := by omega
    have : n * n ≤ n * (B + n * V) := Nat.mul_le_mul_left n (by nlinarith)
    omega
  · subst h
    have : n * (B + 1) ≤ n * n := Nat.mul_le_mul_left n hBn
    rw [Nat.mul_add, Nat.mul_one] at this
    simp only [Nat.mul_zero, Nat.add_zero]
    omega
  · subst h
    simp only [Nat.mul_zero, Nat.add_zero]
    have e1 : A + f (e + 1) + 1 = n := by omega
    have e2 : B + f e + 1 = n := by omega
    have e3 : n * B + n * f e + n = n * n := by
      rw [← Nat.mul_add, ← Nat.mul_succ, Nat.succ_eq_add_one, e2]
    have key : n * n - 1 - (A + n * B) = f (e + 1) + n * f e := by
      generalize n * B = X at e3 ⊢
      generalize n * f e = Y at e3 ⊢
      generalize n * n = Z at e3 ⊢
      omega
    rw [key]
    exact ⟨join_div hn h1, join_mod h1⟩

private def initF (d z : ℕ) (gb : Bool → Bool → Bool) : Fm :=
  boolFn 2 (fun v => gb (v 0) (v 1))
    (fun i => if i = 0 then .both (inrF z (d - 2)) (.E (d - 2) (d - 1)) else inrF z (d - 2))

private theorem initF_truth {n m d z : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (hd : 2 ≤ d)
    (hz : d ≤ z) (gb : Bool → Bool → Bool) (t : ℕ) :
    truth n m σ (initF d z gb) t =
      gb (decide (numberAt n t 0 d < n * n) &&
          adj m ((n * n - 1 - numberAt n t 0 d) / n) ((n * n - 1 - numberAt n t 0 d) % n))
        (decide (numberAt n t 0 d < n * n)) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 + 1 := ⟨d - 2, by omega⟩
  let f : ℕ → ℕ := fun j => dig n t (0 + j + 1)
  have hf : ∀ j, f j < n := fun j => digit_lt hn t _
  have hpos : numberAt n t 0 (e + 1 + 1) = value n f (e + 1 + 1) := rfl
  have hA := init_arith hn f hf e
  have hinr : truth n m σ (inrF z (e + 1 + 1 - 2)) t =
      decide (numberAt n t 0 (e + 1 + 1) < n * n) := by
    apply Bool.eq_iff_iff.mpr
    rw [show e + 1 + 1 - 2 = e by omega, inrF_truth hn t e (by omega), decide_eq_true_iff, hpos,
      hA.1, value_zero_iff f hf e]
    simp [f]
  unfold initF
  rw [boolFn_truth]
  simp only [show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega, if_true, if_pos rfl,
    show ¬ (1 : ℕ) = 0 by omega, if_false, truth, hinr]
  congr 1
  by_cases hlt : numberAt n t 0 (e + 1 + 1) < n * n
  · have hz0 : value n f e = 0 := hA.1.mp (hpos ▸ hlt)
    obtain ⟨hq, hr⟩ := hA.2 hz0
    rw [hpos, hq, hr]
    simp [hpos ▸ hlt, f, show e + 1 + 1 - 2 = e by omega, show e + 1 + 1 - 1 = e + 1 by omega]
  · simp [hlt]

private theorem initF_valid {r K d : ℕ} (hd : 2 ≤ d) (hr : 2 * d + 1 ≤ r) (gb : Bool → Bool → Bool) :
    valid r K (initF d (2 * d) gb) := by
  unfold initF
  refine boolFn_valid (by omega) _ _ _ fun i _ => ?_
  have hi := inrF_valid (K := K) (show 2 * d < r by omega) (d - 2) (by omega)
  split
  · exact ⟨hi, by omega, by omega⟩
  · exact hi

private def blocks : ℕ → List Fm → List Rule
  | _, [] => []
  | k, f :: fs => rules k f ++ blocks (k + size f) fs

private def resPos (k : ℕ) (fs : List Fm) (j : ℕ) : ℕ := k + ((fs.take (j + 1)).map size).sum

private theorem blocks_length : ∀ (k : ℕ) (fs : List Fm), (blocks k fs).length = (fs.map size).sum
  | _, [] => rfl
  | k, f :: fs => by
    simp only [blocks, List.length_append, rules_length, blocks_length (k + size f) fs,
      List.map_cons, List.sum_cons]

private theorem blocks_wf {r D K : ℕ} : ∀ (k : ℕ) (fs : List Fm), K ≤ k →
    (∀ f ∈ fs, valid r K f) → wfAux r D true k (blocks k fs) = true
  | _, [], _, _ => by simp [blocks, wfAux]
  | k, f :: fs, hk, hv => by
    simp only [blocks, wf_append, rules_length, Bool.and_eq_true]
    exact ⟨rules_wf f hk (hv f (by simp)),
      blocks_wf (k + size f) fs (by omega) (fun g hg => hv g (by simp [hg]))⟩

private theorem blocks_eval {n r m K : ℕ} {prv : List ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) :
    ∀ (fs : List Fm) (cur : List ℕ), K ≤ cur.length → (∀ f ∈ fs, valid r K f) →
    (∀ i, 1 ≤ i → i ≤ K → getRel cur i = maskOf (n ^ r) (σ i)) →
    ∀ j, j < fs.length →
      getRel (grow n r m prv cur (blocks cur.length fs)) (resPos cur.length fs j) =
        maskOf (n ^ r) (truth n m σ (fs.getD j (.rel 0)))
  | [], _, _, _, _, j, hj => by simp at hj
  | f :: fs, cur, hK, hv, hσ, j, hj => by
    let cur' := grow n r m prv cur (rules cur.length f)
    have hlen : cur'.length = cur.length + size f := by simp [cur', grow_length, rules_length]
    have hf := rules_eval f (prv := prv) (m := m) hn hK (hv f (by simp)) hσ
    have hσ' : ∀ i, 1 ≤ i → i ≤ K → getRel cur' i = maskOf (n ^ r) (σ i) := fun i h1 h2 =>
      (grow_get n r m prv cur (rules cur.length f) h1 (by omega)).trans (hσ i h1 h2)
    simp only [blocks, grow_append]
    change getRel (grow n r m prv cur' (blocks (cur.length + size f) fs)) _ = _
    rw [← hlen]
    cases j with
    | zero =>
      have hp : resPos cur.length (f :: fs) 0 = cur'.length := by
        simp [resPos, hlen]
      have hsz := size_pos f
      rw [hp, grow_get n r m prv cur' _ (by omega) le_rfl, hlen, hf]
      rfl
    | succ j =>
      have hp : resPos cur.length (f :: fs) (j + 1) = resPos cur'.length fs j := by
        simp [resPos, hlen, List.take_succ_cons, Nat.add_assoc]
      rw [hp, blocks_eval hn fs cur' (by omega) (fun g hg => hv g (by simp [hg])) hσ' j
        (by simpa using hj)]
      rfl

private theorem sum_take_le (fs : List Fm) (k : ℕ) :
    ((fs.take k).map size).sum ≤ (fs.map size).sum := by
  calc ((fs.take k).map size).sum
      ≤ ((fs.take k).map size).sum + ((fs.drop k).map size).sum := Nat.le_add_right _ _
    _ = (fs.map size).sum := by rw [← List.sum_append, ← List.map_append, List.take_append_drop]

private theorem grow_prevs (n r m : ℕ) (prv : List ℕ) :
    ∀ (cur l : List ℕ), grow n r m prv cur (l.map Rule.prev) = cur ++ l.map (getRel prv)
  | cur, [] => by simp [grow]
  | cur, i :: l => by
    change grow n r m prv (cur ++ [evalRule n r m prv cur (.prev i)]) (l.map Rule.prev) = _
    rw [grow_prevs n r m prv _ l]
    simp [evalRule]

private theorem wf_prevs {r D : ℕ} (o : Bool) :
    ∀ (j : ℕ) (l : List ℕ), (∀ i ∈ l, 1 ≤ i ∧ i ≤ D) → wfAux r D o j (l.map Rule.prev) = true
  | _, [], _ => by simp [wfAux]
  | j, i :: l, h => by
    simp only [List.map_cons, wfAux, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h i (by simp), wf_prevs o (j + 1) l (fun x hx => h x (by simp [hx]))⟩

private def stIdx (fs : List Fm) : List ℕ := (List.range fs.length).map (resPos (fs.length + 2) fs)

private def tmpl (fs : List Fm) : List Rule :=
  .eq 1 1 :: .prev 1 :: ((stIdx fs).map Rule.prev ++ blocks (fs.length + 2) fs)

private theorem tmpl_length (fs : List Fm) :
    (tmpl fs).length = fs.length + 2 + (fs.map size).sum := by
  simp [tmpl, stIdx, blocks_length]
  omega

private theorem resPos_bounds (fs : List Fm) (j : ℕ) (hj : j < fs.length) :
    1 ≤ resPos (fs.length + 2) fs j ∧ resPos (fs.length + 2) fs j ≤ (tmpl fs).length := by
  have := sum_take_le fs (j + 1)
  rw [tmpl_length]
  simp only [resPos]
  omega

private theorem tmpl_wf {r : ℕ} (hr : 1 ≤ r) (fs : List Fm)
    (hv : ∀ f ∈ fs, valid r (fs.length + 2) f) : WellFormed r true (tmpl fs) = true := by
  unfold WellFormed
  simp only [tmpl, List.isEmpty_cons, Bool.not_false, Bool.true_and, wfAux, wf_append,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨by omega, by simp⟩, ?_, ?_⟩
  · apply wf_prevs
    intro i hi
    simp only [stIdx, List.mem_map, List.mem_range] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    exact resPos_bounds fs j hj
  · have hk : 0 + 1 + 1 + ((stIdx fs).map Rule.prev).length = fs.length + 2 := by
      simp [stIdx]; omega
    rw [hk]
    exact blocks_wf _ _ le_rfl hv

private theorem tmpl_round {n r m : ℕ} (hn : 0 < n) (fs : List Fm) (prv : List ℕ)
    (σ : ℕ → ℕ → Bool) (hv : ∀ f ∈ fs, valid r (fs.length + 2) f)
    (h1 : ∀ t, σ 1 t = true)
    (h2 : getRel prv 1 = maskOf (n ^ r) (σ 2))
    (hs : ∀ j, j < fs.length →
      getRel prv (resPos (fs.length + 2) fs j) = maskOf (n ^ r) (σ (3 + j))) :
    getRel (round n r m (tmpl fs) prv) 1 = maskOf (n ^ r) (fun _ => true) ∧
    ∀ j, j < fs.length → getRel (round n r m (tmpl fs) prv) (resPos (fs.length + 2) fs j) =
      maskOf (n ^ r) (truth n m σ (fs.getD j (.rel 0))) := by
  let cur0 : List ℕ := [evalRule n r m prv [] (.eq 1 1), evalRule n r m prv [evalRule n r m prv [] (.eq 1 1)] (.prev 1)] ++
    (stIdx fs).map (getRel prv)
  have hround : round n r m (tmpl fs) prv = grow n r m prv cur0 (blocks (fs.length + 2) fs) := by
    change grow n r m prv [] (tmpl fs) = _
    simp only [tmpl]
    change grow n r m prv [] ([.eq 1 1, .prev 1] ++ ((stIdx fs).map Rule.prev ++
      blocks (fs.length + 2) fs)) = _
    rw [grow_append, grow_append, grow_prevs]
    rfl
  have hlen : cur0.length = fs.length + 2 := by simp [cur0, stIdx]
  have hfull : evalRule n r m prv [] (.eq 1 1) = maskOf (n ^ r) (fun _ => true) := by
    simp only [evalRule]
    exact mask_congr fun t _ => by simp
  have hσ : ∀ i, 1 ≤ i → i ≤ fs.length + 2 → getRel cur0 i = maskOf (n ^ r) (σ i) := by
    intro i hi1 hi2
    rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with h | h | h
    · subst h
      simp only [cur0, getRel]
      rw [show (1 : ℕ) - 1 = 0 by rfl]
      simp only [List.cons_append, List.getD_cons_zero]
      rw [hfull]
      exact mask_congr fun t _ => (h1 t).symm
    · subst h
      simp only [cur0, getRel]
      simp only [List.cons_append, show (2 : ℕ) - 1 = 0 + 1 by rfl, List.getD_cons_succ,
        List.getD_cons_zero, evalRule]
      exact h2
    · obtain ⟨j, rfl⟩ : ∃ j, i = 3 + j := ⟨i - 3, by omega⟩
      have hj : j < fs.length := by omega
      simp only [cur0, getRel]
      simp only [List.cons_append, show 3 + j - 1 = j + 1 + 1 by omega, List.getD_cons_succ]
      rw [List.getD_eq_getElem?_getD]
      simp [stIdx, hj]
      exact hs j hj
  rw [hround]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [grow_get n r m prv cur0 _ le_rfl (by omega)]
    simp [cur0, getRel, hfull]
  · have := blocks_eval (prv := prv) (m := m) (K := fs.length + 2) hn fs cur0 (by omega) hv hσ j hj
    rw [hlen] at this
    exact this

private theorem iter_succ' (n r m : ℕ) (T : List Rule) :
    ∀ (k : ℕ) (s : List ℕ), iter n r m T (k + 1) s = round n r m T (iter n r m T k s)
  | 0, s => rfl
  | k + 1, s => by
    change iter n r m T (k + 1) (round n r m T s) = _
    rw [iter_succ' n r m T k]
    rfl

private def flagIn (a c d ρ : ℕ) (Pv : ℕ → (ℕ → Bool) → Bool) (x : ℕ) : Fm :=
  if x < a then .rel (3 + x) else probeF a c d ρ (Pv (x - a))

private def cellIn (a c q d ρ : ℕ) (Pv : ℕ → (ℕ → Bool) → Bool) (x : ℕ) : Fm :=
  if x < a + q then flagIn a c d ρ Pv x else nbF a d ρ ((x - a - q) / c) ((x - a - q) % c)

private def iteF (b x y : Fm) : Fm := .either (.both b x) (.both (.neg b) y)

private def stateF (a c q d ρ : ℕ) (Pv : ℕ → (ℕ → Bool) → Bool) (FV GV : ℕ → (ℕ → Bool) → Bool)
    (f0v : ℕ → Bool) (g0v : ℕ → Bool → Bool → Bool) (j : ℕ) : Fm :=
  if j < a then
    iteF (.rel 2) (boolFn (a + q) (FV j) (flagIn a c d ρ Pv)) (if f0v j then TT else FF)
  else
    iteF (.rel 2) (boolFn (a + q + (2 * ρ + 1) * c) (GV (j - a)) (cellIn a c q d ρ Pv))
      (initF d (2 * d) (g0v (j - a)))

private def PvOf {q c ρ : ℕ} (P : Fin q → (Fin (2 * ρ + 1) → Fin c → Bool) → Bool) (j : ℕ)
    (v : ℕ → Bool) : Bool :=
  if h : j < q then P ⟨j, h⟩ (fun j' b' => v (j'.val * c + b'.val)) else false

private def FVOf {a q : ℕ} (F : (Fin a → Bool) → (Fin q → Bool) → Fin a → Bool) (i : ℕ)
    (v : ℕ → Bool) : Bool :=
  if h : i < a then F (fun i' => v i'.val) (fun j => v (a + j.val)) ⟨i, h⟩ else false

private def GVOf {a q c ρ : ℕ}
    (G : (Fin a → Bool) → (Fin q → Bool) → (Fin (2 * ρ + 1) → Fin c → Bool) → Fin c → Bool)
    (b : ℕ) (v : ℕ → Bool) : Bool :=
  if h : b < c then
    G (fun i => v i.val) (fun j => v (a + j.val)) (fun j' b' => v (a + q + (j'.val * c + b'.val)))
      ⟨b, h⟩
  else false

private def f0Of {a : ℕ} (f0 : Fin a → Bool) (i : ℕ) : Bool := if h : i < a then f0 ⟨i, h⟩ else false

private def g0Of {c : ℕ} (g0 : Bool → Bool → Fin c → Bool) (b : ℕ) (u w : Bool) : Bool :=
  if h : b < c then g0 u w ⟨b, h⟩ else false

private def fsOf (a c q d ρ : ℕ) (P : Fin q → (Fin (2 * ρ + 1) → Fin c → Bool) → Bool)
    (F : (Fin a → Bool) → (Fin q → Bool) → Fin a → Bool)
    (G : (Fin a → Bool) → (Fin q → Bool) → (Fin (2 * ρ + 1) → Fin c → Bool) → Fin c → Bool)
    (f0 : Fin a → Bool) (g0 : Bool → Bool → Fin c → Bool) : List Fm :=
  (List.range (a + c)).map (stateF a c q d ρ (PvOf P) (FVOf F) (GVOf G) (f0Of f0) (g0Of g0))

private theorem fsOf_length (a c q d ρ : ℕ) P F G f0 g0 :
    (fsOf a c q d ρ P F G f0 g0).length = a + c := by simp [fsOf]

private theorem fsOf_getD (a c q d ρ : ℕ) P F G f0 g0 (j : ℕ) (hj : j < a + c) :
    (fsOf a c q d ρ P F G f0 g0).getD j (.rel 0) =
      stateF a c q d ρ (PvOf P) (FVOf F) (GVOf G) (f0Of f0) (g0Of g0) j := by
  simp [fsOf, List.getD_eq_getElem?_getD, hj]

private theorem fsOf_valid {a c q d ρ r : ℕ} (hd : 2 ≤ d) (hr : 2 * d + 1 ≤ r) P F G f0 g0 :
    ∀ f ∈ fsOf a c q d ρ P F G f0 g0, valid r ((fsOf a c q d ρ P F G f0 g0).length + 2) f := by
  rw [fsOf_length]
  intro f hf
  simp only [fsOf, List.mem_map, List.mem_range] at hf
  obtain ⟨j, hj, rfl⟩ := hf
  have h2 : valid r (a + c + 2) (.rel 2) := ⟨by omega, by omega⟩
  have hfl : ∀ x, x < a + q → valid r (a + c + 2) (flagIn a c d ρ (PvOf P) x) := by
    intro x _
    unfold flagIn
    split
    · exact ⟨by omega, by omega⟩
    · exact probeF_valid (by omega) hr _
  unfold stateF
  split
  · refine ⟨⟨h2, boolFn_valid (by omega) _ _ _ hfl⟩, ⟨h2, ?_⟩⟩
    split <;> simp [TT, FF, valid] <;> omega
  · refine ⟨⟨h2, boolFn_valid (by omega) _ _ _ fun x hx => ?_⟩, ⟨h2, initF_valid hd hr _⟩⟩
    unfold cellIn
    split
    · exact hfl x (by omega)
    · have hc : 0 < c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · subst h; simp at hx; omega
        · exact h
      exact nbF_valid (by omega) hr _ _ (Nat.mod_lt _ hc)

private theorem sem_one {n d a : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool} (t : ℕ) :
    sem n d a nf Fl Cl 1 t = true := by simp [sem]

private theorem sem_two {n d a : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool} (t : ℕ) :
    sem n d a nf Fl Cl 2 t = nf := by simp [sem]

private theorem sem_flag {n d a : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool} (i t : ℕ)
    (hi : i < a) : sem n d a nf Fl Cl (3 + i) t = Fl i := by
  simp only [sem]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 3 + i - 3 = i by omega]

private theorem sem_cell {n d a : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool} (b t : ℕ) :
    sem n d a nf Fl Cl (3 + (a + b)) t = Cl (numberAt n t 0 d) b := by
  simp only [sem]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show 3 + (a + b) - 3 - a = b by omega]

private theorem iteF_truth {n m d a : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool}
    (X Y : Fm) (t : ℕ) :
    truth n m (sem n d a nf Fl Cl) (iteF (.rel 2) X Y) t =
      if nf then truth n m (sem n d a nf Fl Cl) X t else truth n m (sem n d a nf Fl Cl) Y t := by
  simp only [iteF, truth, sem_two]
  cases nf <;> simp

private theorem flagIn_truth {n r m d a c ρ : ℕ} {nf : Bool} {Fl : ℕ → Bool} {Cl : ℕ → ℕ → Bool}
    (hn : 0 < n) (hd : 1 ≤ d) (hr : 2 * d + 1 ≤ r) (Pv : ℕ → (ℕ → Bool) → Bool) (x t : ℕ)
    (ht : t < n ^ r) :
    truth n m (sem n d a nf Fl Cl) (flagIn a c d ρ Pv x) t =
      if x < a then Fl x else (List.range (n ^ d)).any (fun y => Pv (x - a) (fun i =>
        if i < (2 * ρ + 1) * c then nbT n d ρ Cl y (i / c) (i % c) else false)) := by
  unfold flagIn
  split
  · rename_i h; simp only [truth]; exact sem_flag x t h
  · exact probeF_truth hn hd hr _ t ht

private theorem probe_P {n d c q ρ : ℕ} (P : Fin q → (Fin (2 * ρ + 1) → Fin c → Bool) → Bool)
    (Cl : ℕ → ℕ → Bool) (j : Fin q) :
    (List.range (n ^ d)).any (fun y => PvOf P j.val (fun i =>
        if i < (2 * ρ + 1) * c then nbT n d ρ Cl y (i / c) (i % c) else false)) =
      (List.range (n ^ d)).any (fun p => P j (fun j' b =>
        decide (ρ ≤ p + j'.val ∧ p + j'.val < n ^ d + ρ) && Cl (p + j'.val - ρ) b.val)) := by
  congr 1
  funext y
  unfold PvOf
  rw [dif_pos j.isLt]
  congr 1
  funext j' b
  dsimp only
  rw [if_pos (pair_lt j'.isLt b.isLt), (divmod_pair b.isLt).1, (divmod_pair b.isLt).2]
  rfl

private theorem mask_const (N : ℕ) (b : Bool) :
    maskOf N (fun _ => b) = if b = true then 2 ^ N - 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [mask_bit]
  cases b
  · simp
  · simp [Nat.testBit_two_pow_sub_one]

private theorem mask_false (N : ℕ) : maskOf N (fun _ => false) = 0 := by
  simpa using mask_const N false

private theorem getRel_zeros (T : List Rule) (i : ℕ) : getRel (T.map fun _ => 0) i = 0 := by
  simp only [getRel, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases T[i - 1]? <;> rfl

private theorem pos_eq (n d t : ℕ) :
    numberAt n t 0 d = (List.range d).foldl (fun acc j => acc * n + (n - 1 - dig n t (j + 1))) 0 := by
  simp [numberAt, value]

private theorem main_aux (a c q ρ : ℕ) (f0 : Fin a → Bool) (g0 : Bool → Bool → Fin c → Bool)
    (P : Fin q → (Fin (2 * ρ + 1) → Fin c → Bool) → Bool)
    (F : (Fin a → Bool) → (Fin q → Bool) → Fin a → Bool)
    (G : (Fin a → Bool) → (Fin q → Bool) → (Fin (2 * ρ + 1) → Fin c → Bool) → Fin c → Bool)
    (d : ℕ) (hd : 2 ≤ d) (n m : ℕ) (fl : ℕ → Fin a → Bool) (ce : ℕ → ℕ → Fin c → Bool)
    (hn : 1 ≤ n) (h0 : fl 0 = f0)
    (hinit : ∀ p : ℕ, p < n ^ d → ce 0 p = g0 (decide (p < n * n) &&
      adj m ((n * n - 1 - p) / n) ((n * n - 1 - p) % n)) (decide (p < n * n)))
    (hF : ∀ k : ℕ, fl (k + 1) = F (fl k) (fun j => (List.range (n ^ d)).any (fun p =>
      P j (fun j' b => decide (ρ ≤ p + j'.val ∧ p + j'.val < n ^ d + ρ) && ce k (p + j'.val - ρ) b))))
    (hG : ∀ k p : ℕ, p < n ^ d → ce (k + 1) p = G (fl k) (fun j => (List.range (n ^ d)).any (fun p =>
      P j (fun j' b => decide (ρ ≤ p + j'.val ∧ p + j'.val < n ^ d + ρ) && ce k (p + j'.val - ρ) b)))
      (fun j' b => decide (ρ ≤ p + j'.val ∧ p + j'.val < n ^ d + ρ) && ce k (p + j'.val - ρ) b))
    (k : ℕ) :
    (∀ i : Fin a, getRel (iter n (2 * d + 1) m (tmpl (fsOf a c q d ρ P F G f0 g0)) (k + 1)
        ((tmpl (fsOf a c q d ρ P F G f0 g0)).map fun _ => 0))
        (resPos ((fsOf a c q d ρ P F G f0 g0).length + 2) (fsOf a c q d ρ P F G f0 g0) i.val) =
        (if fl k i = true then 2 ^ (n ^ (2 * d + 1)) - 1 else 0)) ∧
    (∀ b : Fin c, getRel (iter n (2 * d + 1) m (tmpl (fsOf a c q d ρ P F G f0 g0)) (k + 1)
        ((tmpl (fsOf a c q d ρ P F G f0 g0)).map fun _ => 0))
        (resPos ((fsOf a c q d ρ P F G f0 g0).length + 2) (fsOf a c q d ρ P F G f0 g0) (a + b.val)) =
        maskOf (n ^ (2 * d + 1)) (fun t => ce k ((List.range d).foldl
          (fun acc j => acc * n + (n - 1 - dig n t (j + 1))) 0) b)) := by
  have hn0 : 0 < n := by omega
  have hd1 : 1 ≤ d := by omega
  have hr : 2 * d + 1 ≤ 2 * d + 1 := le_rfl
  set fs := fsOf a c q d ρ P F G f0 g0 with hfs
  set T := tmpl fs with hT
  have hlen : fs.length = a + c := fsOf_length a c q d ρ P F G f0 g0
  have hv := fsOf_valid (r := 2 * d + 1) hd hr P F G f0 g0
  let Flk : ℕ → ℕ → Bool := fun k i => if h : i < a then fl k ⟨i, h⟩ else false
  let Clk : ℕ → ℕ → ℕ → Bool := fun k p b => if h : b < c then ce k p ⟨b, h⟩ else false

  have hprobe : ∀ (nf : Bool) (k : ℕ) (j : Fin q) (t : ℕ), t < n ^ (2 * d + 1) →
      truth n m (sem n d a nf (Flk k) (Clk k)) (flagIn a c d ρ (PvOf P) (a + j.val)) t =
        (List.range (n ^ d)).any (fun p => P j (fun j' b =>
          decide (ρ ≤ p + j'.val ∧ p + j'.val < n ^ d + ρ) && ce k (p + j'.val - ρ) b)) := by
    intro nf k j t ht
    rw [flagIn_truth hn0 hd1 hr _ _ t ht, if_neg (by omega), Nat.add_sub_cancel_left,
      probe_P P (Clk k) j]
    congr 1
    funext p
    congr 1
    funext j' b
    simp [Clk, b.isLt]
  have hflag : ∀ (nf : Bool) (k : ℕ) (i : Fin a) (t : ℕ), t < n ^ (2 * d + 1) →
      truth n m (sem n d a nf (Flk k) (Clk k)) (flagIn a c d ρ (PvOf P) i.val) t = fl k i := by
    intro nf k i t ht
    rw [flagIn_truth hn0 hd1 hr _ _ t ht, if_pos i.isLt]
    simp [Flk, i.isLt]
  have key : ∀ k, getRel (iter n (2 * d + 1) m T (k + 1) (T.map fun _ => 0)) 1 =
        maskOf (n ^ (2 * d + 1)) (fun _ => true) ∧
      ∀ j, j < a + c → getRel (iter n (2 * d + 1) m T (k + 1) (T.map fun _ => 0))
        (resPos (fs.length + 2) fs j) =
        maskOf (n ^ (2 * d + 1)) (sem n d a true (Flk k) (Clk k) (3 + j)) := by
    intro k
    induction k with
    | zero =>
      have hR := tmpl_round (m := m) hn0 fs (T.map fun _ => 0)
        (sem n d a false (fun _ => false) (fun _ _ => false)) hv sem_one
        (by rw [getRel_zeros]; rw [mask_congr (fun t _ => sem_two t)]; exact (mask_false _).symm)
        (fun j hj => by
          rw [getRel_zeros, mask_congr (q := fun _ => false) (fun t _ => by
            simp only [sem, if_neg (show ¬ 3 + j = 1 by omega), if_neg (show ¬ 3 + j = 2 by omega)]
            split <;> rfl)]
          exact (mask_false _).symm)
      refine ⟨hR.1, fun j hj => ?_⟩
      have hget : fs.getD j (.rel 0) =
          stateF a c q d ρ (PvOf P) (FVOf F) (GVOf G) (f0Of f0) (g0Of g0) j :=
        fsOf_getD a c q d ρ P F G f0 g0 j hj
      have h2 := hR.2 j (by omega)
      rw [hget] at h2
      refine h2.trans (mask_congr fun t ht => ?_)
      unfold stateF
      split
      · rename_i hja
        rw [iteF_truth]
        simp only [Bool.false_eq_true, ite_false]
        rw [sem_flag j t hja]
        have hf0 : Flk 0 j = f0Of f0 j := by simp [Flk, f0Of, hja, h0]
        rw [hf0]
        cases h : f0Of f0 j <;> simp [TT_truth, FF_truth]
      · rename_i hja
        obtain ⟨b, rfl⟩ : ∃ b, j = a + b := ⟨j - a, by omega⟩
        have hb : b < c := by omega
        rw [iteF_truth]
        simp only [Bool.false_eq_true, ite_false]
        rw [Nat.add_sub_cancel_left, initF_truth hn0 hd (by omega), sem_cell]
        simp only [Clk, dif_pos hb, g0Of]
        rw [hinit _ (numberAt_lt hn0 t 0 d)]
    | succ k ih =>
      have hR := tmpl_round (m := m) hn0 fs (iter n (2 * d + 1) m T (k + 1) (T.map fun _ => 0))
        (sem n d a true (Flk k) (Clk k)) hv sem_one
        (by rw [ih.1]; exact mask_congr fun t _ => (sem_two t).symm)
        (fun j hj => ih.2 j (by omega))
      rw [iter_succ' n (2 * d + 1) m T (k + 1)]
      refine ⟨hR.1, fun j hj => ?_⟩
      have hget : fs.getD j (.rel 0) =
          stateF a c q d ρ (PvOf P) (FVOf F) (GVOf G) (f0Of f0) (g0Of g0) j :=
        fsOf_getD a c q d ρ P F G f0 g0 j hj
      have h2 := hR.2 j (by omega)
      rw [hget] at h2
      refine h2.trans (mask_congr fun t ht => ?_)
      unfold stateF
      split
      · rename_i hja
        rw [iteF_truth]
        simp only [ite_true]
        rw [boolFn_truth, sem_flag j t hja]
        simp only [FVOf, dif_pos hja, Flk]
        rw [hF k]
        congr 1
        · funext i
          rw [if_pos (by omega : i.val < a + q)]
          exact hflag true k i t ht
        · funext j'
          rw [if_pos (by omega : a + j'.val < a + q)]
          exact hprobe true k j' t ht
      · rename_i hja
        obtain ⟨b, rfl⟩ : ∃ b, j = a + b := ⟨j - a, by omega⟩
        have hb : b < c := by omega
        rw [iteF_truth]
        simp only [ite_true]
        rw [boolFn_truth, sem_cell, Nat.add_sub_cancel_left]
        simp only [GVOf, dif_pos hb, Clk]
        rw [hG k _ (numberAt_lt hn0 t 0 d)]
        congr 1
        · funext i
          rw [if_pos (by omega : i.val < a + q + (2 * ρ + 1) * c)]
          unfold cellIn
          rw [if_pos (by omega : i.val < a + q)]
          exact hflag true k i t ht
        · funext j'
          rw [if_pos (by omega : a + j'.val < a + q + (2 * ρ + 1) * c)]
          unfold cellIn
          rw [if_pos (by omega : a + j'.val < a + q)]
          exact hprobe true k j' t ht
        · funext j' b'
          have hpl := pair_lt (M := 2 * ρ + 1) j'.isLt b'.isLt
          rw [if_pos (by omega : a + q + (j'.val * c + b'.val) < a + q + (2 * ρ + 1) * c)]
          unfold cellIn
          rw [if_neg (by omega : ¬ a + q + (j'.val * c + b'.val) < a + q),
            show a + q + (j'.val * c + b'.val) - a - q = j'.val * c + b'.val by omega,
            (divmod_pair b'.isLt).1, (divmod_pair b'.isLt).2, nbF_truth hn0 hd1 hr _ _ t ht]
          simp [nbT, Clk, b'.isLt]
  obtain ⟨_, h2⟩ := key k
  refine ⟨fun i => ?_, fun b => ?_⟩
  · rw [h2 i.val (by omega), mask_congr (q := fun _ => fl k i) (fun t _ => by
      rw [sem_flag i.val t i.isLt]; simp [Flk, i.isLt]), mask_const]
  · rw [h2 (a + b.val) (by omega)]
    apply mask_congr
    intro t _
    rw [sem_cell, ← pos_eq]
    simp [Clk, b.isLt]

end PEqualNP.Outside.L_lib_25472_aux.A

namespace PEqualNP.Outside.L_lib_25472_aux.B

inductive Instr
  | push (k : ℕ) (tbl : List ℕ) (next : ℕ)
  | pop (k : ℕ) (tbl : List ℕ) (w : ℕ) (next : ℕ)
  | peek (k : ℕ) (tbl : List ℕ) (w : ℕ) (next : ℕ)
  | load (tbl : List ℕ) (next : ℕ)
  | branch (tbl : List ℕ) (next₁ next₂ : ℕ)
  | goto (tbl : List ℕ)
  | halt
  deriving DecidableEq, Repr

structure Cfg where
  pc : Option ℕ
  state : ℕ
  stk : List (List ℕ)
  deriving DecidableEq, Repr

def topIndex (st : List ℕ) : ℕ :=
  match st with
  | [] => 0
  | s :: _ => s + 1

def exec (i : Instr) (v : ℕ) (S : List (List ℕ)) : Cfg :=
  match i with
  | .push k tbl next => ⟨some next, v, S.set k (tbl.getD v 0 :: S.getD k [])⟩
  | .pop k tbl w next =>
    ⟨some next, tbl.getD (v * w + topIndex (S.getD k [])) 0, S.set k (S.getD k []).tail⟩
  | .peek k tbl w next => ⟨some next, tbl.getD (v * w + topIndex (S.getD k [])) 0, S⟩
  | .load tbl next => ⟨some next, tbl.getD v 0, S⟩
  | .branch tbl next₁ next₂ => ⟨some (if tbl.getD v 0 ≠ 0 then next₁ else next₂), v, S⟩
  | .goto tbl => ⟨some (tbl.getD v 0), v, S⟩
  | .halt => ⟨none, v, S⟩

def step (P : List Instr) (c : Cfg) : Cfg :=
  match c.pc with
  | none => c
  | some n =>
    match P[n]? with
    | none => ⟨none, c.state, c.stk⟩
    | some i => exec i c.state c.stk

structure Code where
  prog : List Instr
  nstk : ℕ
  pc₀ : ℕ
  state₀ : ℕ
  kin : ℕ
  kout : ℕ
  deriving DecidableEq, Repr

def Code.init (c : Code) (input : List ℕ) : Cfg :=
  ⟨some c.pc₀, c.state₀, (List.replicate c.nstk []).set c.kin input⟩

def Code.run (c : Code) (input : List ℕ) (t : ℕ) : Cfg :=
  (step c.prog)^[t] (c.init input)

def Code.outputsWithin (c : Code) (input : List ℕ) (t : ℕ) (out : List ℕ) : Prop :=
  (c.run input t).pc = none ∧ (c.run input t).stk.getD c.kout [] = out

open Turing

def symIn : Bool ⊕ Bool → ℕ
  | Sum.inl false => 0 | Sum.inl true => 1 | Sum.inr false => 2 | Sum.inr true => 3

def bitCode (b : Bool) : ℕ := if b then 1 else 0

def symOut : ℕ → Bool ⊕ Bool
  | 0 => Sum.inl false | 1 => Sum.inl true | 2 => Sum.inr false | _ => Sum.inr true

theorem symOut_symIn (x : Bool ⊕ Bool) : symOut (symIn x) = x := by
  rcases x with (_ | _) | (_ | _) <;> rfl

theorem symIn_lt (x : Bool ⊕ Bool) : symIn x < 4 := by
  rcases x with (_ | _) | (_ | _) <;> simp [symIn]

theorem bitCode_le (b : Bool) : bitCode b ≤ 1 := by
  cases b <;> simp [bitCode]

theorem step_of_pc_none (P : List Instr) (c : Cfg) (h : c.pc = none) : step P c = c := by
  unfold step; rw [h]

theorem iterate_step_of_pc_none (P : List Instr) (c : Cfg) (h : c.pc = none) (t : ℕ) :
    (step P)^[t] c = c :=
  Function.iterate_fixed (step_of_pc_none P c h) t

theorem Code.outputsWithin_mono (c : Code) (input : List ℕ) {t t' : ℕ} (h : t ≤ t')
    (out : List ℕ) : c.outputsWithin input t out → c.outputsWithin input t' out := by
  intro ho
  have hrun : c.run input t' = c.run input t := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
    unfold Code.run
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact iterate_step_of_pc_none _ _ ho.1 s
  unfold Code.outputsWithin
  rw [hrun]
  exact ho

section Flatten

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

def subs : TM2.Stmt Γ Λ σ → List (TM2.Stmt Γ Λ σ)
  | .push k f q => .push k f q :: subs q
  | .peek k f q => .peek k f q :: subs q
  | .pop k f q => .pop k f q :: subs q
  | .load a q => .load a q :: subs q
  | .branch f q₁ q₂ => .branch f q₁ q₂ :: (subs q₁ ++ subs q₂)
  | .goto f => [.goto f]
  | .halt => [.halt]

theorem subs_head (q : TM2.Stmt Γ Λ σ) : ∃ t, subs q = q :: t := by
  cases q <;> (rw [subs]; exact ⟨_, rfl⟩)

def Placed (L : List (TM2.Stmt Γ Λ σ)) (p : ℕ) (q : TM2.Stmt Γ Λ σ) : Prop :=
  ∃ A B, L = A ++ subs q ++ B ∧ A.length = p

theorem Placed.get {L : List (TM2.Stmt Γ Λ σ)} {p : ℕ} {q : TM2.Stmt Γ Λ σ}
    (h : Placed L p q) : L[p]? = some q := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  obtain ⟨t, ht⟩ := subs_head q
  rw [ht]
  simp

theorem Placed.le {L : List (TM2.Stmt Γ Λ σ)} {p : ℕ} {q : TM2.Stmt Γ Λ σ}
    (h : Placed L p q) : p + (subs q).length ≤ L.length := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  simp only [List.length_append]
  omega

theorem Placed.sub {L : List (TM2.Stmt Γ Λ σ)} {p : ℕ} {q r : TM2.Stmt Γ Λ σ}
    (h : Placed L p q) (X Y : List (TM2.Stmt Γ Λ σ)) (hq : subs q = q :: (X ++ subs r ++ Y)) :
    Placed L (p + 1 + X.length) r := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  refine ⟨A ++ q :: X, Y ++ B, ?_, ?_⟩
  · rw [hq]; simp
  · simp; omega

theorem forall₂_tail {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : List.Forall₂ R l₁.tail l₂.tail := by
  cases h with
  | nil => exact List.Forall₂.nil
  | cons _ h2 => exact h2

theorem forall₂_singleton {α β : Type} {R : α → β → Prop} {l₁ : List α} {y : β}
    (h : List.Forall₂ R l₁ [y]) : ∃ s, l₁ = [s] ∧ R s y := by
  cases h with
  | cons h1 h3 => cases h3; exact ⟨_, rfl, h1⟩

theorem exists_placed (M : Λ → TM2.Stmt Γ Λ σ) (ls : List Λ) (l : Λ) (h : l ∈ ls) :
    ∃ p, Placed ((ls.map fun l => subs (M l)).flatten) p (M l) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨((s.map fun l => subs (M l)).flatten).length, (s.map fun l => subs (M l)).flatten,
    (t.map fun l => subs (M l)).flatten, by simp, rfl⟩

end Flatten

structure Env (K : Type) [DecidableEq K] (Γ : K → Type) (Λ σ : Type) where
  M : Λ → TM2.Stmt Γ Λ σ
  nσ : ℕ
  nσ_pos : 0 < nσ
  num : σ → ℕ
  σof : ℕ → σ
  σof_num : ∀ v, σof (num v) = v
  num_lt : ∀ v, num v < nσ
  nK : ℕ
  numK : K → ℕ
  numK_lt : ∀ k, numK k < nK
  numK_inj : Function.Injective numK
  L : List (TM2.Stmt Γ Λ σ)
  start : Λ → ℕ
  placed_start : ∀ l, Placed L (start l) (M l)
  k₀ : K
  inSym : ℕ → Γ k₀
  k₁ : K
  outBit : Γ k₁ → ℕ

namespace Env

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (E : Env K Γ Λ σ)

def W : ℕ := 4 + E.nσ * E.L.length + 1

theorem W_pos : 0 < E.W := by unfold W; omega

def decS (s : ℕ) : Option (Σ k, Γ k) :=
  if s < 4 then some ⟨E.k₀, E.inSym s⟩
  else match E.L[(s - 4) / E.nσ]? with
    | some (.push k f _) => some ⟨k, f (E.σof ((s - 4) % E.nσ))⟩
    | _ => none

def decode (k : K) (s : ℕ) : Option (Γ k) :=
  match E.decS s with
  | some ⟨k', y⟩ => if h : k' = k then some (h ▸ y) else none
  | none => none

theorem decode_of_decS {k : K} {s : ℕ} {y : Γ k} (h : E.decS s = some ⟨k, y⟩) :
    E.decode k s = some y := by
  simp [decode, h]

theorem decode_in {s : ℕ} (h : s < 4) : E.decode E.k₀ s = some (E.inSym s) :=
  E.decode_of_decS (by simp [decS, h])

theorem decode_push {p : ℕ} {k : K} {f : σ → Γ k} {r : TM2.Stmt Γ Λ σ}
    (h : E.L[p]? = some (.push k f r)) {a : ℕ} (ha : a < E.nσ) :
    E.decode k (4 + (a + E.nσ * p)) = some (f (E.σof a)) := by
  apply E.decode_of_decS
  unfold decS
  have e : 4 + (a + E.nσ * p) - 4 = a + E.nσ * p := by omega
  have h4 : ¬ (4 + (a + E.nσ * p) < 4) := by omega
  simp only [h4, ↓reduceIte]
  rw [e, Nat.add_mul_div_left _ _ E.nσ_pos, Nat.div_eq_of_lt ha, zero_add, h,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem decode_lt {k : K} {s : ℕ} {y : Γ k} (h : E.decode k s = some y) : s + 1 < E.W := by
  by_contra hc
  unfold W at hc
  have hd : E.decS s = none := by
    unfold decS
    have h1 : E.L.length ≤ (s - 4) / E.nσ := by
      rw [Nat.le_div_iff_mul_le E.nσ_pos, Nat.mul_comm]
      omega
    have h4 : ¬ (s < 4) := by omega
    simp only [h4, ↓reduceIte]
    rw [List.getElem?_eq_none h1]
  simp [decode, hd] at h

def arg (k : K) : ℕ → Option (Γ k)
  | 0 => none
  | s + 1 => E.decode k s

theorem top_spec {k : K} {ns : List ℕ} {ys : List (Γ k)}
    (h : List.Forall₂ (fun s y => E.decode k s = some y) ns ys) :
    topIndex ns < E.W ∧ E.arg k (topIndex ns) = ys.head? := by
  cases h with
  | nil => exact ⟨E.W_pos, rfl⟩
  | cons h1 _ => exact ⟨E.decode_lt h1, by simpa [topIndex, arg] using h1⟩

def tbl1 (g : ℕ → ℕ) : List ℕ := (List.range E.nσ).map g

def tbl2 (g : ℕ → ℕ → ℕ) : List ℕ :=
  (List.range (E.nσ * E.W)).map fun i => g (i / E.W) (i % E.W)

theorem tbl1_get (g : ℕ → ℕ) {a : ℕ} (ha : a < E.nσ) : (E.tbl1 g)[a]?.getD 0 = g a := by
  simp [tbl1, ha]

theorem tbl2_get (g : ℕ → ℕ → ℕ) {a c : ℕ} (ha : a < E.nσ) (hc : c < E.W) :
    (E.tbl2 g)[a * E.W + c]?.getD 0 = g a c := by
  have hlt : a * E.W + c < E.nσ * E.W :=
    calc a * E.W + c < a * E.W + E.W := by omega
      _ = (a + 1) * E.W := by ring
      _ ≤ E.nσ * E.W := Nat.mul_le_mul_right _ ha
  have h1 : (a * E.W + c) / E.W = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ E.W_pos, Nat.div_eq_of_lt hc, zero_add]
  have h2 : (a * E.W + c) % E.W = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  simp [tbl2, hlt, h1, h2]

def pcOf : Option Λ → ℕ
  | some l => E.start l
  | none => E.L.length

def instrOf (p : ℕ) : TM2.Stmt Γ Λ σ → Instr
  | .push k _ _ => .push (E.numK k) (E.tbl1 fun a => 4 + (a + E.nσ * p)) (p + 1)
  | .peek k f _ =>
    .peek (E.numK k) (E.tbl2 fun a c => E.num (f (E.σof a) (E.arg k c))) E.W (p + 1)
  | .pop k f _ =>
    .pop (E.numK k) (E.tbl2 fun a c => E.num (f (E.σof a) (E.arg k c))) E.W (p + 1)
  | .load f _ => .load (E.tbl1 fun a => E.num (f (E.σof a))) (p + 1)
  | .branch f q₁ _ =>
    .branch (E.tbl1 fun a => if f (E.σof a) then 1 else 0) (p + 1) (p + 1 + (subs q₁).length)
  | .goto f => .goto (E.tbl1 fun a => E.start (f (E.σof a)))
  | .halt => .branch [] E.L.length E.L.length

def finTbl : List ℕ :=
  E.tbl2 fun _ c => match E.arg E.k₁ c with
    | some y => E.outBit y
    | none => 0

def P : List Instr :=
  E.L.mapIdx E.instrOf ++
    [.pop (E.numK E.k₁) E.finTbl E.W (E.L.length + 1),
     .push (E.numK E.k₁) [0, 1] (E.L.length + 2),
     .halt]

theorem step_at {p : ℕ} {q : TM2.Stmt Γ Λ σ} (h : E.L[p]? = some q) (a : ℕ)
    (T : List (List ℕ)) : step E.P ⟨some p, a, T⟩ = exec (E.instrOf p q) a T := by
  have hp : p < E.L.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  have : E.P[p]? = some (E.instrOf p q) := by
    unfold P
    rw [List.getElem?_append_left (by simpa using hp), List.getElem?_mapIdx, h]
    rfl
  simp [step, this]

theorem step_fin (i : ℕ) (I : Instr)
    (h : [Instr.pop (E.numK E.k₁) E.finTbl E.W (E.L.length + 1),
      Instr.push (E.numK E.k₁) [0, 1] (E.L.length + 2), Instr.halt][i]? = some I)
    (a : ℕ) (T : List (List ℕ)) : step E.P ⟨some (E.L.length + i), a, T⟩ = exec I a T := by
  have : E.P[E.L.length + i]? = some I := by
    unfold P
    rw [List.getElem?_append_right (by simp)]
    simpa using h
  simp [step, this]

def StkRel (T : List (List ℕ)) (S : ∀ k, List (Γ k)) : Prop :=
  T.length = E.nK ∧
    ∀ k, List.Forall₂ (fun s y => E.decode k s = some y) (T.getD (E.numK k) []) (S k)

variable {E}

theorem StkRel.set {T : List (List ℕ)} {S : ∀ k, List (Γ k)} (h : E.StkRel T S) (k : K)
    {ns : List ℕ} {ys : List (Γ k)}
    (h2 : List.Forall₂ (fun s y => E.decode k s = some y) ns ys) :
    E.StkRel (T.set (E.numK k) ns) (Function.update S k ys) := by
  refine ⟨by simp [h.1], fun k' => ?_⟩
  by_cases hk : k' = k
  · subst hk
    have hlt : E.numK k' < T.length := by rw [h.1]; exact E.numK_lt k'
    simpa [List.getD_eq_getElem?_getD, hlt] using h2
  · have hne : E.numK k ≠ E.numK k' := fun e => hk (E.numK_inj e).symm
    rw [Function.update_of_ne hk]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne] using h.2 k'

theorem StkRel.init (k : K) {ns : List ℕ} {ys : List (Γ k)}
    (h2 : List.Forall₂ (fun s y => E.decode k s = some y) ns ys) :
    E.StkRel ((List.replicate E.nK []).set (E.numK k) ns)
      (Function.update (fun _ => []) k ys) := by
  refine StkRel.set ⟨by simp, fun k' => ?_⟩ k h2
  simp [List.getD_eq_getElem?_getD, E.numK_lt k']

variable (E)

theorem sim_stmt (q : TM2.Stmt Γ Λ σ) : ∀ (p : ℕ) (v : σ) (S : ∀ k, List (Γ k))
    (T : List (List ℕ)), Placed E.L p q → E.StkRel T S →
    ∃ t ≤ (subs q).length, ∃ T', (step E.P)^[t] ⟨some p, E.num v, T⟩ =
        ⟨some (E.pcOf (TM2.stepAux q v S).l), E.num (TM2.stepAux q v S).var, T'⟩ ∧
      E.StkRel T' (TM2.stepAux q v S).stk := by
  induction q with
  | push k f q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    have hd := E.decode_push hp.get (E.num_lt v)
    rw [E.σof_num] at hd
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) v (Function.update S k (f v :: S k)) _
      (hp.sub [] [] (by simp [subs])) (hr.set k (List.Forall₂.cons hd (hr.2 k)))
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v)] using h
  | peek k f q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    obtain ⟨htop, harg⟩ := E.top_spec (hr.2 k)
    rw [List.getD_eq_getElem?_getD] at htop harg
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) (f v (S k).head?) S T
      (hp.sub [] [] (by simp [subs])) hr
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl2_get _ (E.num_lt v) htop, harg, E.σof_num] using h
  | pop k f q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    obtain ⟨htop, harg⟩ := E.top_spec (hr.2 k)
    rw [List.getD_eq_getElem?_getD] at htop harg
    have htail : List.Forall₂ (fun s y => E.decode k s = some y)
        (T.getD (E.numK k) []).tail (S k).tail := by
      exact forall₂_tail (hr.2 k)
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) (f v (S k).head?) (Function.update S k (S k).tail) _
      (hp.sub [] [] (by simp [subs])) (hr.set k htail)
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl2_get _ (E.num_lt v) htop, harg, E.σof_num] using h
  | load a q ih =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    obtain ⟨t, ht, T', h, hr'⟩ := ih (p + 1) (a v) S T (hp.sub [] [] (by simp [subs])) hr
    refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa using hr'⟩
    rw [Function.iterate_succ_apply, hs]
    simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num] using h
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    cases hf : f v
    · obtain ⟨t, ht, T', h, hr'⟩ := ih₂ (p + 1 + (subs q₁).length) v S T
        (hp.sub (subs q₁) [] (by simp [subs])) hr
      refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa [hf] using hr'⟩
      rw [Function.iterate_succ_apply, hs]
      simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num, hf] using h
    · obtain ⟨t, ht, T', h, hr'⟩ := ih₁ (p + 1) v S T
        (hp.sub [] (subs q₂) (by simp [subs])) hr
      refine ⟨t + 1, by simp [subs]; omega, T', ?_, by simpa [hf] using hr'⟩
      rw [Function.iterate_succ_apply, hs]
      simpa [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num, hf] using h
  | goto f =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    refine ⟨1, by simp [subs], T, ?_, by simpa using hr⟩
    rw [Function.iterate_one, hs]
    simp [instrOf, exec, E.tbl1_get _ (E.num_lt v), E.σof_num, pcOf]
  | halt =>
    intro p v S T hp hr
    have hs := E.step_at hp.get (E.num v) T
    refine ⟨1, by simp [subs], T, ?_, by simpa using hr⟩
    rw [Function.iterate_one, hs]
    simp [instrOf, exec, pcOf]

def Rel (c : TM2.Cfg Γ Λ σ) (X : Cfg) : Prop :=
  X.pc = some (E.pcOf c.l) ∧ X.state = E.num c.var ∧ E.StkRel X.stk c.stk

theorem iterate_bind_none {α : Type} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

theorem sim_run : ∀ (n : ℕ) (c c' : TM2.Cfg Γ Λ σ) (X : Cfg),
    (flip bind (TM2.step E.M))^[n] (some c) = some c' → E.Rel c X →
    ∃ t ≤ E.L.length * n, E.Rel c' ((step E.P)^[t] X) := by
  intro n
  induction n with
  | zero =>
    intro c c' X h hr
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h
    exact ⟨0, by simp, hr⟩
  | succ n ih =>
    intro c c' X h hr
    rw [Function.iterate_succ_apply] at h
    obtain ⟨l, v, S⟩ := c
    obtain ⟨pc, a, T⟩ := X
    obtain ⟨h1, h2, h3⟩ := hr
    simp only at h1 h2 h3
    subst h1 h2
    cases l with
    | none =>
      have : flip bind (TM2.step E.M) (some (⟨none, v, S⟩ : TM2.Cfg Γ Λ σ)) = none := rfl
      rw [this, iterate_bind_none] at h
      cases h
    | some l =>
      have : flip bind (TM2.step E.M) (some (⟨some l, v, S⟩ : TM2.Cfg Γ Λ σ)) =
          some (TM2.stepAux (E.M l) v S) := rfl
      rw [this] at h
      obtain ⟨t₁, ht₁, T', hs, hr'⟩ := E.sim_stmt (E.M l) (E.start l) v S T (E.placed_start l) h3
      have hle := (E.placed_start l).le
      obtain ⟨t₂, ht₂, hfin⟩ := ih _ c' ((step E.P)^[t₁] ⟨some (E.start l), E.num v, T⟩) h
        (by rw [hs]; exact ⟨rfl, rfl, hr'⟩)
      refine ⟨t₂ + t₁, ?_, ?_⟩
      · rw [Nat.mul_succ]; omega
      · rw [Function.iterate_add_apply]; exact hfin

theorem sim_fin (a : ℕ) (ha : a < E.nσ) (T : List (List ℕ)) (hT : T.length = E.nK) (s : ℕ)
    (y : Γ E.k₁) (hs : T.getD (E.numK E.k₁) [] = [s]) (hy : E.decode E.k₁ s = some y)
    (hb : E.outBit y ≤ 1) :
    ∃ T', (step E.P)^[3] ⟨some E.L.length, a, T⟩ = ⟨none, E.outBit y, T'⟩ ∧
      T'.getD (E.numK E.k₁) [] = [E.outBit y] := by
  have hlt : E.numK E.k₁ < T.length := by rw [hT]; exact E.numK_lt _
  have e1 := E.step_fin 0 _ rfl a T
  have e2 := E.step_fin 1 _ rfl
  have e3 := E.step_fin 2 _ rfl
  have hget : E.finTbl.getD (a * E.W + (s + 1)) 0 = E.outBit y := by
    unfold finTbl
    rw [List.getD_eq_getElem?_getD, E.tbl2_get _ ha (E.decode_lt hy)]
    simp [arg, hy]
  have hpush : [0, 1].getD (E.outBit y) 0 = E.outBit y := by
    generalize E.outBit y = c at hb
    interval_cases c <;> rfl
  refine ⟨(T.set (E.numK E.k₁) []).set (E.numK E.k₁) [E.outBit y], ?_, ?_⟩
  · simp only [Function.iterate_succ_apply, Function.iterate_zero, id, Nat.add_zero] at e1 ⊢
    rw [e1]
    simp only [exec, hs, topIndex, hget, List.tail_cons]
    rw [e2]
    simp only [exec, hpush]
    rw [e3]
    simp [exec, List.getD_eq_getElem?_getD, hlt]
  · simp [List.getD_eq_getElem?_getD, hlt]

end Env

section Compile

variable (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool ⊕ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)

noncomputable def σEquiv : tm.σ ≃ Fin (@Fintype.card tm.σ tm.σFin) :=
  @Fintype.equivFin tm.σ tm.σFin

noncomputable def kEquiv : tm.K ≃ Fin (@Fintype.card tm.K tm.kFin) :=
  @Fintype.equivFin tm.K tm.kFin

noncomputable def flatList : List (TM2.Stmt tm.Γ tm.Λ tm.σ) :=
  ((@Finset.univ tm.Λ tm.ΛFin).toList.map fun l => subs (tm.m l)).flatten

theorem flatList_placed (l : tm.Λ) : ∃ p, Placed (flatList tm) p (tm.m l) :=
  exists_placed tm.m _ l (by simp)

end Compile

open Turing

section CompileBool

variable (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)

noncomputable def envOfBool : Env tm.K tm.Γ tm.Λ tm.σ where
  M := tm.m
  nσ := @Fintype.card tm.σ tm.σFin
  nσ_pos := @Fintype.card_pos tm.σ tm.σFin ⟨tm.initialState⟩
  num v := (σEquiv tm v).val
  σof n := if h : n < @Fintype.card tm.σ tm.σFin then (σEquiv tm).symm ⟨n, h⟩ else tm.initialState
  σof_num v := by simp
  num_lt v := (σEquiv tm v).isLt
  nK := @Fintype.card tm.K tm.kFin
  numK k := (kEquiv tm k).val
  numK_lt k := (kEquiv tm k).isLt
  numK_inj := fun a b h => (kEquiv tm).injective (Fin.ext h)
  L := flatList tm
  start l := Classical.choose (flatList_placed tm l)
  placed_start l := Classical.choose_spec (flatList_placed tm l)
  k₀ := tm.k₀
  inSym n := eIn.symm (decide (n = 1))
  k₁ := tm.k₁
  outBit y := bitCode (eOut y)

theorem compileBool :
    ∃ (c : Code) (d : ℕ), ∀ (l : List Bool) (b : Bool) (n : ℕ),
      (flip bind (Turing.TM2.step tm.m))^[n] (some (Turing.initList tm (l.map eIn.invFun))) =
          some (Turing.haltList tm [eOut.invFun b]) →
      c.outputsWithin (l.map (fun b => cond b 1 0)) (d * n + d) [bitCode b] := by
  let E := envOfBool tm eIn eOut
  refine ⟨⟨E.P, E.nK, E.start tm.main, E.num tm.initialState, E.numK tm.k₀, E.numK tm.k₁⟩,
    E.L.length + 3, fun l b n hrun => ?_⟩

  have hin : List.Forall₂ (fun s y => E.decode tm.k₀ s = some y)
      (l.map (fun b => cond b 1 0)) (l.map eIn.invFun) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun x _ => ?_
    have hlt : (cond x 1 0 : ℕ) < 4 := by cases x <;> simp
    have := E.decode_in hlt
    cases x <;> simpa [E, envOfBool] using this
  have hstk : (Turing.initList tm (l.map eIn.invFun)).stk =
      Function.update (fun _ => []) tm.k₀ (l.map eIn.invFun) := by
    funext k
    by_cases hk : k = tm.k₀
    · subst hk; simp [Turing.initList]
    · simp [Turing.initList, hk]
  have hrel : E.Rel (Turing.initList tm (l.map eIn.invFun))
      ⟨some (E.start tm.main), E.num tm.initialState,
        (List.replicate E.nK []).set (E.numK tm.k₀) (l.map (fun b => cond b 1 0))⟩ := by
    refine ⟨rfl, rfl, ?_⟩
    rw [hstk]
    exact Env.StkRel.init tm.k₀ hin
  obtain ⟨t, ht, hpc, hst, hsr⟩ := E.sim_run n _ _ _ hrun hrel

  generalize hX : (step E.P)^[t] _ = X at hpc hst hsr
  obtain ⟨pc, a, T⟩ := X
  simp only at hpc hst hsr
  have hout : (Turing.haltList tm [eOut.invFun b]).stk tm.k₁ = [eOut.invFun b] := by
    simp [Turing.haltList]
  have h2 := hsr.2 tm.k₁
  rw [hout] at h2
  obtain ⟨s, hs, hy⟩ : ∃ s, T.getD (E.numK tm.k₁) [] = [s] ∧
      E.decode tm.k₁ s = some (eOut.invFun b) := by
    exact forall₂_singleton (R := fun s y => E.decode tm.k₁ s = some y) h2
  have hbit : E.outBit (eOut.invFun b) = bitCode b := by simp [E, envOfBool]
  obtain ⟨T', hfin, hT'⟩ := E.sim_fin a (by rw [hst]; exact E.num_lt _) T hsr.1 s
    (eOut.invFun b) hs hy (by rw [hbit]; exact bitCode_le b)
  have hpc' : pc = some E.L.length := hpc
  subst hpc'
  rw [← hX, ← Function.iterate_add_apply, hbit] at hfin
  rw [hbit] at hT'
  refine Code.outputsWithin_mono _ _ (t := 3 + t) ?_ _ ?_
  · have : E.L.length * n ≤ (E.L.length + 3) * n := Nat.mul_le_mul_right _ (by omega)
    omega
  · unfold Code.outputsWithin Code.run Code.init
    simp only
    rw [hfin]
    exact ⟨rfl, hT'⟩

end CompileBool

theorem eval_le (p : Polynomial ℕ) (x : ℕ) (hx : 1 ≤ x) :
    p.eval x ≤ p.eval 1 * x ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  simp only [one_pow, mul_one]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right hx
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem self_le_pow (s n : ℕ) (hn : 2 ≤ n) : s ≤ n ^ s := by
  induction s with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : 1 ≤ n ^ k := Nat.one_le_pow _ _ (by omega)
    nlinarith

theorem cube_bound (n : ℕ) (hn : 2 ≤ n) : n * n + 3 ≤ n ^ 3 := by
  have h : n ^ 3 = n * n * n := by ring
  rw [h]
  have h2 : 4 ≤ n * n := by nlinarith
  nlinarith

theorem polyBound : ∀ p : Polynomial ℕ, ∃ e : ℕ, ∀ n : ℕ, 2 ≤ n → p.eval (n * n) + n * n + 2 ≤ n ^ e := by
  intro p
  refine ⟨p.eval 1 + 2 * p.natDegree + 3, ?_⟩
  intro n hn
  have h1 : 1 ≤ n * n := by nlinarith
  have hA := eval_le p (n * n) h1
  have hs := self_le_pow (p.eval 1) n hn
  have hpow : (n * n) ^ p.natDegree = n ^ (2 * p.natDegree) := by
    rw [← pow_two, ← pow_mul]
  have hm : 1 ≤ n ^ (p.eval 1 + 2 * p.natDegree) := Nat.one_le_pow _ _ (by omega)
  have hA2 : p.eval (n * n) ≤ n ^ (p.eval 1 + 2 * p.natDegree) := by
    calc p.eval (n * n) ≤ p.eval 1 * (n * n) ^ p.natDegree := hA
      _ ≤ n ^ p.eval 1 * (n * n) ^ p.natDegree := Nat.mul_le_mul_right _ hs
      _ = n ^ (p.eval 1 + 2 * p.natDegree) := by rw [hpow, pow_add]
  have h3 := cube_bound n hn
  have hsplit : n ^ (p.eval 1 + 2 * p.natDegree + 3)
      = n ^ (p.eval 1 + 2 * p.natDegree) * n ^ 3 := by rw [pow_add]
  rw [hsplit]
  have hB : n * n + 2 ≤ (n * n + 2) * n ^ (p.eval 1 + 2 * p.natDegree) :=
    Nat.le_mul_of_pos_right _ hm
  calc p.eval (n * n) + n * n + 2
      ≤ n ^ (p.eval 1 + 2 * p.natDegree) + (n * n + 2) * n ^ (p.eval 1 + 2 * p.natDegree) := by
        omega
    _ = n ^ (p.eval 1 + 2 * p.natDegree) * (n * n + 3) := by ring
    _ ≤ n ^ (p.eval 1 + 2 * p.natDegree) * n ^ 3 := Nat.mul_le_mul_left _ h3

def ib : Instr → ℕ
  | .push _ tbl next => tbl.sum + next
  | .pop _ tbl _ next => tbl.sum + next
  | .peek _ tbl _ next => tbl.sum + next
  | .load tbl next => tbl.sum + next
  | .branch tbl n1 n2 => tbl.sum + n1 + n2
  | .goto tbl => tbl.sum
  | .halt => 0

def bnd (c : Code) : ℕ := 2 + c.pc₀ + c.state₀ + (c.prog.map ib).sum

theorem getD_le_sum (l : List ℕ) (x : ℕ) : l.getD x 0 ≤ l.sum := by
  induction l generalizing x with
  | nil => simp
  | cons h t ih =>
    cases x with
    | zero => simp
    | succ x =>
      simp only [List.getD_cons_succ, List.sum_cons]
      have := ih x
      omega

theorem ib_le {P : List Instr} {n : ℕ} {i : Instr} (h : P[n]? = some i) :
    ib i ≤ (P.map ib).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? h))

def Good (B K : ℕ) (X : Cfg) : Prop :=
  (∀ j, X.pc = some j → j < B) ∧ X.state < B ∧ X.stk.length = K ∧ ∀ l ∈ X.stk, ∀ x ∈ l, x < B

theorem getD_bound {B : ℕ} {S : List (List ℕ)} (h : ∀ l ∈ S, ∀ x ∈ l, x < B) (k : ℕ) :
    ∀ x ∈ S.getD k [], x < B := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : S[k]? with
  | none => simp
  | some l => exact h l (List.mem_of_getElem? hk)

theorem getD_set (S : List (List ℕ)) (k j : ℕ) (v : List ℕ) :
    (S.set k v).getD j [] = if j = k ∧ k < S.length then v else S.getD j [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : k = j
  · subst h1
    by_cases h2 : k < S.length
    · simp [h2]
    · simp [h2, List.getElem?_eq_none (by omega : S.length ≤ k)]
  · simp [h1, Ne.symm h1]

theorem set_bound {B : ℕ} {S : List (List ℕ)} (h : ∀ l ∈ S, ∀ x ∈ l, x < B) (k : ℕ)
    {v : List ℕ} (hv : ∀ x ∈ v, x < B) : ∀ l ∈ S.set k v, ∀ x ∈ l, x < B := by
  intro l hl
  rcases List.mem_or_eq_of_mem_set hl with h' | h'
  · exact h l h'
  · subst h'; exact hv

theorem good_step (c : Code) {X : Cfg} (h : Good (bnd c) c.nstk X) :
    Good (bnd c) c.nstk (step c.prog X) := by
  obtain ⟨hpc, hst, hlen, hel⟩ := h
  obtain ⟨pc, v, S⟩ := X
  simp only at hpc hst hlen hel
  cases pc with
  | none => exact ⟨hpc, hst, hlen, hel⟩
  | some n =>
    unfold step
    simp only
    cases hP : c.prog[n]? with
    | none => exact ⟨fun j hj => by simp at hj, hst, hlen, hel⟩
    | some i =>
      have hib := ib_le hP
      have hB : (c.prog.map ib).sum < bnd c := by unfold bnd; omega
      have htb : ∀ (tbl : List ℕ) (x : ℕ), tbl.sum ≤ ib i → tbl.getD x 0 < bnd c :=
        fun tbl x h => by have := getD_le_sum tbl x; omega
      cases i with
      | push k tbl next =>
        simp only [ib] at hib htb
        refine ⟨fun j hj => ?_, hst, by simp [exec, hlen], ?_⟩
        · simp [exec] at hj; omega
        · simp only [exec]
          refine set_bound hel k fun x hx => ?_
          rcases List.mem_cons.mp hx with h' | h'
          · subst h'; exact htb tbl _ (by omega)
          · exact getD_bound hel k x h'
      | pop k tbl w next =>
        simp only [ib] at hib htb
        refine ⟨fun j hj => ?_, htb tbl _ (by omega), by simp [exec, hlen], ?_⟩
        · simp [exec] at hj; omega
        · simp only [exec]
          exact set_bound hel k fun x hx => getD_bound hel k x (List.mem_of_mem_tail hx)
      | peek k tbl w next =>
        simp only [ib] at hib htb
        exact ⟨fun j hj => by simp [exec] at hj; omega, htb tbl _ (by omega), hlen, hel⟩
      | load tbl next =>
        simp only [ib] at hib htb
        exact ⟨fun j hj => by simp [exec] at hj; omega, htb tbl _ (by omega), hlen, hel⟩
      | branch tbl n1 n2 =>
        simp only [ib] at hib htb
        refine ⟨fun j hj => ?_, hst, hlen, hel⟩
        simp only [exec, Option.some.injEq] at hj
        split at hj <;> omega
      | goto tbl =>
        simp only [ib] at hib htb
        exact ⟨fun j hj => by
          simp only [exec, Option.some.injEq] at hj
          rw [← hj]
          exact htb tbl v le_rfl, hst, hlen, hel⟩
      | halt => exact ⟨fun j hj => by simp [exec] at hj, hst, hlen, hel⟩

theorem len_step (P : List Instr) (X : Cfg) (k : ℕ) :
    ((step P X).stk.getD k []).length ≤ (X.stk.getD k []).length + 1 := by
  obtain ⟨pc, v, S⟩ := X
  cases pc with
  | none => simp [step]
  | some n =>
    unfold step
    cases hP : P[n]? with
    | none => simp [hP]
    | some i =>
      cases i with
      | push k' tbl next =>
        simp only [hP, exec, getD_set]
        by_cases h : k = k' ∧ k' < S.length
        · rw [if_pos h, h.1]
          simp
        · rw [if_neg h]
          omega
      | pop k' tbl w next =>
        simp only [hP, exec, getD_set]
        by_cases h : k = k' ∧ k' < S.length
        · rw [if_pos h, h.1, List.length_tail]
          omega
        · rw [if_neg h]
          omega
      | _ => simp [hP, exec]

def toF {a : ℕ} (f : ℕ → Bool) : Fin a → Bool := fun i => f i.val

def ofF {a : ℕ} (f : Fin a → Bool) (i : ℕ) : Bool := if h : i < a then f ⟨i, h⟩ else false

theorem ofF_toF {a : ℕ} (f : ℕ → Bool) (i : ℕ) (hi : i < a) : ofF (toF (a := a) f) i = f i := by
  unfold ofF toF
  rw [dif_pos hi]

theorem divmod_pair {c j b : ℕ} (hb : b < c) : (j * c + b) / c = j ∧ (j * c + b) % c = b := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < c), Nat.div_eq_of_lt hb,
      Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

def tb (l : List ℕ) (p r : ℕ) : Bool :=
  decide (p < l.length) && (decide (r = 0) || decide (l.reverse.getD p 0 + 1 = r))

def cellN (B : ℕ) (S : List (List ℕ)) (p i : ℕ) : Bool :=
  if i = 0 then true else tb (S.getD ((i - 1) / (B + 1)) []) p ((i - 1) % (B + 1))

def occI (B k : ℕ) : ℕ := 1 + k * (B + 1)

theorem cellN_track (B : ℕ) (S : List (List ℕ)) (p k r : ℕ) (hr : r ≤ B) :
    cellN B S p (occI B k + r) = tb (S.getD k []) p r := by
  have h : occI B k + r - 1 = k * (B + 1) + r := by unfold occI; omega
  have hd := divmod_pair (j := k) (show r < B + 1 by omega)
  unfold cellN
  rw [if_neg (by unfold occI; omega), h, hd.1, hd.2]

theorem cellN_occ (B : ℕ) (S : List (List ℕ)) (p k : ℕ) :
    cellN B S p (occI B k) = decide (p < (S.getD k []).length) := by
  have := cellN_track B S p k 0 (Nat.zero_le _)
  rw [Nat.add_zero] at this
  rw [this]
  simp [tb]

def flagN (B : ℕ) (pc : Option ℕ) (v : ℕ) (ans : Bool) (i : ℕ) : Bool :=
  if i < B then decide (pc = some i) else if i < 2 * B then decide (v + B = i) else ans

def pcD (B : ℕ) (f : ℕ → Bool) : Option ℕ := (List.range B).find? f

def stD (B : ℕ) (f : ℕ → Bool) : ℕ := ((List.range B).find? (fun j => f (B + j))).getD 0

def topD (B : ℕ) (g : ℕ → Bool) (k : ℕ) : ℕ :=
  (((List.range B).find? (fun s => g (k * B + s))).map (· + 1)).getD 0

theorem find_none (f : ℕ → Bool) :
    ∀ B, (∀ i, i < B → f i = false) → (List.range B).find? f = none
  | 0, _ => rfl
  | B + 1, h => by
    rw [List.range_succ, List.find?_append, find_none f B (fun i hi => h i (by omega))]
    simp [h B (by omega)]

theorem find_some (f : ℕ → Bool) (j : ℕ) :
    ∀ B, j < B → (∀ i, i < B → (f i = true ↔ i = j)) → (List.range B).find? f = some j
  | 0, h, _ => by omega
  | B + 1, h, hf => by
    rw [List.range_succ, List.find?_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · rw [find_some f j B h' (fun i hi => hf i (by omega))]
      rfl
    · subst h'
      rw [find_none f j (fun i hi => by
        cases hfi : f i
        · rfl
        · exact absurd ((hf i (by omega)).mp hfi) (by omega))]
      simp [(hf j (by omega)).mpr rfl]

theorem pcD_flag {B : ℕ} {pc : Option ℕ} (hpc : ∀ j, pc = some j → j < B) (g : ℕ → Bool)
    (hg : ∀ i, i < B → g i = decide (pc = some i)) : pcD B g = pc := by
  unfold pcD
  cases pc with
  | none => exact find_none g B (fun i hi => by rw [hg i hi]; simp)
  | some j =>
    exact find_some g j B (hpc j rfl) (fun i hi => by
      rw [hg i hi, decide_eq_true_eq, Option.some.injEq]
      exact eq_comm)

theorem stD_flag {B v : ℕ} (hv : v < B) (g : ℕ → Bool)
    (hg : ∀ j, j < B → g (B + j) = decide (v = j)) : stD B g = v := by
  unfold stD
  rw [find_some (fun j => g (B + j)) v B hv (fun i hi => by
    show g (B + i) = true ↔ i = v
    rw [hg i hi, decide_eq_true_eq]
    exact eq_comm)]
  rfl

theorem topD_spec {B K : ℕ} (S : List (List ℕ)) (hS : S.length = K)
    (hel : ∀ l ∈ S, ∀ x ∈ l, x < B) (g : ℕ → Bool)
    (hg : ∀ k s, k < K → s < B → g (k * B + s) = decide ((S.getD k []).head? = some s))
    (hg' : ∀ j, K * B ≤ j → g j = false) (k : ℕ) : topD B g k = topIndex (S.getD k []) := by
  have hfind : (List.range B).find? (fun s => g (k * B + s)) = (S.getD k []).head? := by
    by_cases hk : k < K
    · cases hl : S.getD k [] with
      | nil => exact find_none _ B (fun i hi => by
          show g (k * B + i) = false
          rw [hg k i hk hi, hl]
          simp)
      | cons x l' =>
        have hx : x < B := getD_bound hel k x (by rw [hl]; simp)
        exact find_some _ x B hx (fun i hi => by
          show g (k * B + i) = true ↔ i = x
          rw [hg k i hk hi, hl]
          simp only [List.head?_cons, Option.some.injEq, decide_eq_true_eq]
          exact eq_comm)
    · have hk' : S.getD k [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      rw [hk']
      exact find_none _ B (fun i hi => hg' _ (le_trans (Nat.mul_le_mul_right B (by omega))
        (Nat.le_add_right _ _)))
  unfold topD
  rw [hfind]
  cases S.getD k [] <;> rfl

def rdN {C : ℕ} (nb : Fin (2 * 1 + 1) → Fin C → Bool) (j i : ℕ) : Bool :=
  if h1 : j < 2 * 1 + 1 then if h2 : i < C then nb ⟨j, h1⟩ ⟨i, h2⟩ else false else false

def nbOf {C : ℕ} (N : ℕ) (ce : ℕ → ℕ → Fin C → Bool) (k p : ℕ) :
    Fin (2 * 1 + 1) → Fin C → Bool :=
  fun j b => decide (1 ≤ p + j.val ∧ p + j.val < N + 1) && ce k (p + j.val - 1) b

theorem rdN_enc {C B N : ℕ} {S : List (List ℕ)} {ce : ℕ → ℕ → Fin C → Bool} {k : ℕ}
    (hce : ∀ p, p < N → ce k p = toF (cellN B S p)) (p j i : ℕ) (hj : j < 3) (hi : i < C) :
    rdN (nbOf N ce k p) j i = (decide (1 ≤ p + j ∧ p + j < N + 1) && cellN B S (p + j - 1) i) := by
  unfold rdN nbOf
  rw [dif_pos hj, dif_pos hi]
  show (decide (1 ≤ p + j ∧ p + j < N + 1) && ce k (p + j - 1) ⟨i, hi⟩) = _
  by_cases h : 1 ≤ p + j ∧ p + j < N + 1
  · rw [hce _ (by omega), decide_eq_true h]
    rfl
  · rw [decide_eq_false h, Bool.false_and, Bool.false_and]

def probeN (B : ℕ) (rd : ℕ → ℕ → Bool) (j : ℕ) : Bool :=
  rd 1 (occI B (j / B)) && !rd 2 (occI B (j / B)) && rd 1 (occI B (j / B) + (1 + j % B))

theorem rev_cons_getD (x : ℕ) (l : List ℕ) (p : ℕ) :
    (x :: l).reverse.getD p 0 =
      if p < l.length then l.reverse.getD p 0 else if p = l.length then x else 0 := by
  rw [List.reverse_cons]
  split
  · rename_i h
    rw [List.getD_append _ _ _ _ (by simpa using h)]
  · rename_i h
    rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_reverse]
    split
    · rename_i h'
      subst h'
      simp
    · rename_i h'
      rw [List.getD_eq_default _ _ (by simp; omega)]

theorem probe_iff (l : List ℕ) (N s : ℕ) (hl : l.length < N) :
    (∃ p, p < N ∧ p < l.length ∧ ¬ (p + 1 < N ∧ p + 1 < l.length) ∧ l.reverse.getD p 0 = s) ↔
      l.head? = some s := by
  cases l with
  | nil => simp
  | cons x l' =>
    simp only [List.length_cons, List.head?_cons, Option.some.injEq]
    simp only [List.length_cons] at hl
    constructor
    · rintro ⟨p, hp, hp1, hp2, hp3⟩
      have hpe : p = l'.length := by omega
      rw [rev_cons_getD, if_neg (by omega), if_pos hpe] at hp3
      exact hp3
    · intro hx
      refine ⟨l'.length, by omega, by omega, by omega, ?_⟩
      rw [rev_cons_getD, if_neg (by omega), if_pos rfl, hx]

def gstep (P : List Instr) (pc : Option ℕ) (v : ℕ) (tp : ℕ → ℕ) : Option ℕ × ℕ :=
  match pc with
  | none => (none, v)
  | some n =>
    match P[n]? with
    | none => (none, v)
    | some (.push _ _ next) => (some next, v)
    | some (.pop k tbl w next) => (some next, tbl.getD (v * w + tp k) 0)
    | some (.peek k tbl w next) => (some next, tbl.getD (v * w + tp k) 0)
    | some (.load tbl next) => (some next, tbl.getD v 0)
    | some (.branch tbl n1 n2) => (some (if tbl.getD v 0 ≠ 0 then n1 else n2), v)
    | some (.goto tbl) => (some (tbl.getD v 0), v)
    | some .halt => (none, v)

theorem gstep_spec (P : List Instr) (X : Cfg) :
    gstep P X.pc X.state (fun k => topIndex (X.stk.getD k [])) =
      ((step P X).pc, (step P X).state) := by
  obtain ⟨pc, v, S⟩ := X
  cases pc with
  | none => rfl
  | some n =>
    unfold gstep step
    cases hP : P[n]? with
    | none => simp [hP]
    | some i => cases i <;> simp [hP, exec]

def gop (P : List Instr) (pc : Option ℕ) (v : ℕ) : Option (ℕ × Option ℕ) :=
  match pc with
  | none => none
  | some n =>
    match P[n]? with
    | some (.push k tbl _) => some (k, some (tbl.getD v 0))
    | some (.pop k _ _ _) => some (k, none)
    | _ => none

def applyOp (op : Option (ℕ × Option ℕ)) (S : List (List ℕ)) : List (List ℕ) :=
  match op with
  | some (k, some s) => S.set k (s :: S.getD k [])
  | some (k, none) => S.set k (S.getD k []).tail
  | none => S

theorem stk_step (P : List Instr) (X : Cfg) :
    (step P X).stk = applyOp (gop P X.pc X.state) X.stk := by
  obtain ⟨pc, v, S⟩ := X
  cases pc with
  | none => rfl
  | some n =>
    unfold gop step
    cases hP : P[n]? with
    | none => simp [hP, applyOp]
    | some i => cases i <;> simp [hP, exec, applyOp]

def cstep (B : ℕ) (op : Option (ℕ × Option ℕ)) (rd : ℕ → ℕ → Bool) (i : ℕ) : Bool :=
  if i = 0 then true else
  match op with
  | some (k', some s) =>
    if k' = (i - 1) / (B + 1) then
      (rd 1 (occI B k') && rd 1 i) ||
        (!rd 1 (occI B k') && (!rd 0 0 || rd 0 (occI B k')) &&
          (decide ((i - 1) % (B + 1) = 0) || decide (s + 1 = (i - 1) % (B + 1))))
    else rd 1 i
  | some (k', none) =>
    if k' = (i - 1) / (B + 1) then rd 1 (occI B k') && rd 2 (occI B k') && rd 1 i else rd 1 i
  | none => rd 1 i

theorem push_tb (l : List ℕ) (s p r : ℕ) :
    ((decide (p < l.length) && tb l p r) ||
      (!decide (p < l.length) && (!decide (1 ≤ p) || decide (1 ≤ p ∧ p - 1 < l.length)) &&
        (decide (r = 0) || decide (s + 1 = r)))) = tb (s :: l) p r := by
  unfold tb
  rw [rev_cons_getD]
  simp only [List.length_cons]
  by_cases h1 : p < l.length
  · simp [h1, show p < l.length + 1 by omega]
  · by_cases h2 : p = l.length
    · subst h2
      by_cases h3 : 1 ≤ l.length
      · simp [h3, show l.length - 1 < l.length by omega]
      · simp [h3]
    · simp [h1, h2, show ¬ p < l.length + 1 by omega]
      omega

theorem pop_tb (l : List ℕ) (N p r : ℕ) (hl : l.length < N) :
    (decide (p < l.length) && decide (p + 1 < N ∧ p + 1 < l.length) && tb l p r) =
      tb l.tail p r := by
  cases l with
  | nil => simp [tb]
  | cons x l' =>
    unfold tb
    rw [rev_cons_getD]
    simp only [List.length_cons, List.tail_cons]
    simp only [List.length_cons] at hl
    by_cases h1 : p < l'.length
    · simp [h1, show p < l'.length + 1 by omega, show p + 1 < N by omega]
    · simp [h1]

theorem cstep_enc (B K N : ℕ) (S : List (List ℕ)) (hS : S.length = K)
    (hlen : ∀ k, (S.getD k []).length < N) (op : Option (ℕ × Option ℕ)) (p : ℕ) (hp : p < N)
    (rd : ℕ → ℕ → Bool)
    (hrd : ∀ j i, j < 3 → i < 1 + K * (B + 1) →
      rd j i = (decide (1 ≤ p + j ∧ p + j < N + 1) && cellN B S (p + j - 1) i))
    (i : ℕ) (hi : i < 1 + K * (B + 1)) :
    cstep B op rd i = cellN B (applyOp op S) p i := by
  by_cases hi0 : i = 0
  · subst hi0
    simp [cstep, cellN]
  have hkK : (i - 1) / (B + 1) < K := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have : K * (B + 1) = (B + 1) * K := Nat.mul_comm _ _
    omega
  generalize hk : (i - 1) / (B + 1) = k at hkK
  have hoI : occI B k < 1 + K * (B + 1) := by
    unfold occI
    have : (k + 1) * (B + 1) ≤ K * (B + 1) := Nat.mul_le_mul_right _ hkK
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hcen : ∀ ii, ii < 1 + K * (B + 1) → rd 1 ii = cellN B S p ii := fun ii hii => by
    rw [hrd 1 ii (by norm_num) hii, decide_eq_true (show 1 ≤ p + 1 ∧ p + 1 < N + 1 by omega),
      Bool.true_and, show p + 1 - 1 = p by omega]
  have hS' : ∀ S' : List (List ℕ), cellN B S' p i = tb (S'.getD k []) p ((i - 1) % (B + 1)) :=
    fun S' => by unfold cellN; rw [if_neg hi0, hk]
  have ho : rd 1 (occI B k) = decide (p < (S.getD k []).length) := by
    rw [hcen _ hoI, cellN_occ]
  have hc : rd 1 i = tb (S.getD k []) p ((i - 1) % (B + 1)) := by rw [hcen i hi, hS']
  have ha : rd 0 0 = decide (1 ≤ p) := by
    rw [hrd 0 0 (by norm_num) (by omega)]
    unfold cellN
    rw [if_pos rfl, Bool.and_true]
    exact decide_eq_decide.mpr (by omega)
  have hlo : rd 0 (occI B k) = decide (1 ≤ p ∧ p - 1 < (S.getD k []).length) := by
    rw [hrd 0 _ (by norm_num) hoI, cellN_occ, ← Bool.decide_and]
    exact decide_eq_decide.mpr (by omega)
  have hro : rd 2 (occI B k) = decide (p + 1 < N ∧ p + 1 < (S.getD k []).length) := by
    rw [hrd 2 _ (by norm_num) hoI, cellN_occ, ← Bool.decide_and]
    exact decide_eq_decide.mpr (by omega)
  unfold cstep
  rw [if_neg hi0, hk]
  rcases op with _ | ⟨k', _ | s⟩
  · simp only [applyOp]
    rw [hcen i hi]
  · simp only [applyOp]
    by_cases hkk : k' = k
    · subst hkk
      rw [if_pos rfl, hS', getD_set, if_pos ⟨rfl, by omega⟩, ho, hro, hc]
      exact pop_tb _ N p _ (hlen _)
    · rw [if_neg hkk, hc, hS', getD_set, if_neg (fun h => hkk h.1.symm)]
  · simp only [applyOp]
    by_cases hkk : k' = k
    · subst hkk
      rw [if_pos rfl, hS', getD_set, if_pos ⟨rfl, by omega⟩, ho, ha, hlo, hc]
      exact push_tb _ s p _
    · rw [if_neg hkk, hc, hS', getD_set, if_neg (fun h => hkk h.1.symm)]

def FOf (c : Code) (fl : Fin (2 * bnd c + 1) → Bool) (pr : Fin (c.nstk * bnd c) → Bool) :
    Fin (2 * bnd c + 1) → Bool :=
  toF (flagN (bnd c)
    (gstep c.prog (pcD (bnd c) (ofF fl)) (stD (bnd c) (ofF fl)) (topD (bnd c) (ofF pr))).1
    (gstep c.prog (pcD (bnd c) (ofF fl)) (stD (bnd c) (ofF fl)) (topD (bnd c) (ofF pr))).2
    (decide (pcD (bnd c) (ofF fl) = none) && decide (topD (bnd c) (ofF pr) c.kout = 2)))

def GOf (c : Code) (fl : Fin (2 * bnd c + 1) → Bool) (_pr : Fin (c.nstk * bnd c) → Bool)
    (nb : Fin (2 * 1 + 1) → Fin (1 + c.nstk * (bnd c + 1)) → Bool) :
    Fin (1 + c.nstk * (bnd c + 1)) → Bool :=
  toF (cstep (bnd c) (gop c.prog (pcD (bnd c) (ofF fl)) (stD (bnd c) (ofF fl))) (rdN nb))

def PfOf (c : Code) (j : Fin (c.nstk * bnd c))
    (nb : Fin (2 * 1 + 1) → Fin (1 + c.nstk * (bnd c + 1)) → Bool) : Bool :=
  probeN (bnd c) (rdN nb) j.val

def f0Of (c : Code) : Fin (2 * bnd c + 1) → Bool :=
  toF (flagN (bnd c) (some c.pc₀) c.state₀ false)

def g0Of (c : Code) (bit inr : Bool) : Fin (1 + c.nstk * (bnd c + 1)) → Bool :=
  toF (cellN (bnd c) ((List.replicate c.nstk []).set c.kin (if inr then [cond bit 1 0] else [])) 0)

def ansAt (c : Code) (inp : List ℕ) : ℕ → Bool
  | 0 => false
  | t + 1 => decide ((c.run inp t).pc = none) &&
      decide (topIndex ((c.run inp t).stk.getD c.kout []) = 2)

theorem pr_enc (c : Code) (N : ℕ) (S : List (List ℕ))
    (hlen : ∀ k, (S.getD k []).length < N) (ce : ℕ → ℕ → Fin (1 + c.nstk * (bnd c + 1)) → Bool)
    (t : ℕ) (hce : ∀ p, p < N → ce t p = toF (cellN (bnd c) S p)) (k s : ℕ) (hk : k < c.nstk)
    (hs : s < bnd c) :
    (List.range N).any (fun p => probeN (bnd c) (rdN (nbOf N ce t p)) (k * bnd c + s)) =
      decide ((S.getD k []).head? = some s) := by
  have hd := divmod_pair (j := k) hs
  have hC1 : occI (bnd c) k + (1 + s) < 1 + c.nstk * (bnd c + 1) := by
    unfold occI
    have : (k + 1) * (bnd c + 1) ≤ c.nstk * (bnd c + 1) := Nat.mul_le_mul_right _ hk
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hC0 : occI (bnd c) k < 1 + c.nstk * (bnd c + 1) := by omega
  have key : ∀ p, p < N → (probeN (bnd c) (rdN (nbOf N ce t p)) (k * bnd c + s) = true ↔
      (p < (S.getD k []).length ∧ ¬ (p + 1 < N ∧ p + 1 < (S.getD k []).length) ∧
        (S.getD k []).reverse.getD p 0 = s)) := by
    intro p hp
    unfold probeN
    rw [hd.1, hd.2, rdN_enc hce p 1 _ (by norm_num) hC0, rdN_enc hce p 2 _ (by norm_num) hC0,
      rdN_enc hce p 1 _ (by norm_num) hC1, show p + 1 - 1 = p by omega,
      show p + 2 - 1 = p + 1 by omega, cellN_occ, cellN_occ, cellN_track _ _ _ _ _ (by omega),
      decide_eq_true (show 1 ≤ p + 1 ∧ p + 1 < N + 1 by omega)]
    unfold tb
    by_cases hr : p + 1 < N
    · rw [decide_eq_true (show 1 ≤ p + 2 ∧ p + 2 < N + 1 by omega)]
      simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, Bool.or_eq_true]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4 | h4⟩
        · omega
        · exact ⟨h1, fun h => h2 h.2, by omega⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, fun h => h2 ⟨hr, h⟩⟩, h1, Or.inr (by omega)⟩
    · rw [decide_eq_false (show ¬ (1 ≤ p + 2 ∧ p + 2 < N + 1) by omega)]
      simp only [Bool.true_and, Bool.false_and, Bool.not_false, Bool.and_true, Bool.and_eq_true,
        decide_eq_true_eq, Bool.or_eq_true]
      constructor
      · rintro ⟨h1, h3, h4 | h4⟩
        · omega
        · exact ⟨h1, fun h => hr h.1, by omega⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h1, Or.inr (by omega)⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, ← probe_iff (S.getD k []) N s (hlen k)]
  constructor
  · intro h
    obtain ⟨p, hp, hpt⟩ := List.any_eq_true.mp h
    have hp' := List.mem_range.mp hp
    exact ⟨p, hp', (key p hp').mp hpt⟩
  · rintro ⟨p, hp, hq⟩
    exact List.any_eq_true.mpr ⟨p, List.mem_range.mpr hp, (key p hp).mpr hq⟩

theorem run_succ (c : Code) (inp : List ℕ) (t : ℕ) :
    c.run inp (t + 1) = step c.prog (c.run inp t) := by
  unfold Code.run
  rw [Function.iterate_succ_apply']

theorem sim (c : Code) (inp : List ℕ) (N : ℕ) (hinp : ∀ x ∈ inp, x < bnd c)
    (hlen : ∀ t k, ((c.run inp t).stk.getD k []).length < N)
    (fl : ℕ → Fin (2 * bnd c + 1) → Bool) (ce : ℕ → ℕ → Fin (1 + c.nstk * (bnd c + 1)) → Bool)
    (h0 : fl 0 = f0Of c) (hinit : ∀ p, p < N → ce 0 p = toF (cellN (bnd c) (c.init inp).stk p))
    (hF : ∀ k, fl (k + 1) =
      FOf c (fl k) (fun j => (List.range N).any (fun p => PfOf c j (nbOf N ce k p))))
    (hG : ∀ k p, p < N → ce (k + 1) p =
      GOf c (fl k) (fun j => (List.range N).any (fun p => PfOf c j (nbOf N ce k p)))
        (nbOf N ce k p)) :
    ∀ t, Good (bnd c) c.nstk (c.run inp t) ∧
      fl t = toF (flagN (bnd c) (c.run inp t).pc (c.run inp t).state (ansAt c inp t)) ∧
      ∀ p, p < N → ce t p = toF (cellN (bnd c) (c.run inp t).stk p)
  | 0 => by
    refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_⟩, h0, hinit⟩
    · simp only [Code.run, Function.iterate_zero, id, Code.init, Option.some.injEq] at hj
      unfold bnd
      omega
    · show c.state₀ < bnd c
      unfold bnd
      omega
    · show ((List.replicate c.nstk []).set c.kin inp).length = c.nstk
      simp
    · show ∀ l ∈ (List.replicate c.nstk []).set c.kin inp, ∀ x ∈ l, x < bnd c
      refine set_bound (fun l hl x hx => ?_) _ hinp
      rw [List.eq_of_mem_replicate hl] at hx
      simp at hx
  | t + 1 => by
    obtain ⟨hg, hfl, hce⟩ := sim c inp N hinp hlen fl ce h0 hinit hF hG t
    have hB : 2 ≤ bnd c := by unfold bnd; omega
    have hpr : ∀ k s, k < c.nstk → s < bnd c →
        ofF (fun j : Fin (c.nstk * bnd c) => (List.range N).any (fun p => PfOf c j (nbOf N ce t p)))
          (k * bnd c + s) = decide (((c.run inp t).stk.getD k []).head? = some s) := by
      intro k s hk hs
      have hlt : k * bnd c + s < c.nstk * bnd c := by
        have : (k + 1) * bnd c ≤ c.nstk * bnd c := Nat.mul_le_mul_right _ hk
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      unfold ofF
      rw [dif_pos hlt]
      exact pr_enc c N _ (hlen t) ce t hce k s hk hs
    have hpr' : ∀ j, c.nstk * bnd c ≤ j → ofF (fun j : Fin (c.nstk * bnd c) =>
        (List.range N).any (fun p => PfOf c j (nbOf N ce t p))) j = false := fun j hj => by
      unfold ofF
      rw [dif_neg (by omega)]
    have htop := topD_spec _ hg.2.2.1 hg.2.2.2 _ hpr hpr'
    have hpc : pcD (bnd c) (ofF (fl t)) = (c.run inp t).pc :=
      pcD_flag hg.1 _ (fun i hi => by rw [hfl, ofF_toF _ _ (by omega)]; simp [flagN, hi])
    have hst : stD (bnd c) (ofF (fl t)) = (c.run inp t).state :=
      stD_flag hg.2.1 _ (fun j hj => by
        rw [hfl, ofF_toF _ _ (by omega)]
        unfold flagN
        rw [if_neg (by omega), if_pos (by omega)]
        exact decide_eq_decide.mpr (by omega))
    refine ⟨run_succ c inp t ▸ good_step c hg, ?_, fun p hp => ?_⟩
    · rw [hF t]
      unfold FOf
      rw [hpc, hst, show topD (bnd c) (ofF fun j : Fin (c.nstk * bnd c) =>
          (List.range N).any (fun p => PfOf c j (nbOf N ce t p))) =
          fun k => topIndex ((c.run inp t).stk.getD k []) from funext htop, gstep_spec,
        run_succ]
      rfl
    · rw [hG t p hp]
      unfold GOf
      rw [hpc, hst, run_succ, stk_step]
      funext i
      unfold toF
      exact cstep_enc (bnd c) c.nstk N _ hg.2.2.1 (hlen t) _ p hp _
        (fun j ii hj hii => rdN_enc hce p j ii hj hii) i.val i.isLt

theorem len_run (c : Code) (inp : List ℕ) :
    ∀ t k, ((c.run inp t).stk.getD k []).length ≤ inp.length + t
  | 0, k => by
    show (((List.replicate c.nstk []).set c.kin inp).getD k []).length ≤ inp.length + 0
    rw [getD_set]
    split
    · simp
    · rw [List.getD_eq_getElem?_getD]
      cases h : (List.replicate c.nstk ([] : List ℕ))[k]? with
      | none => simp
      | some l =>
        rw [List.eq_of_mem_replicate (List.mem_of_getElem? h)]
        simp
  | t + 1, k => by
    rw [run_succ]
    have := len_step c.prog (c.run inp t) k
    have := len_run c inp t k
    omega

theorem final (c : Code) (inp : List ℕ) (T : ℕ) (b : Bool)
    (hout : c.outputsWithin inp T [bitCode b]) (hinp : ∀ x ∈ inp, x < bnd c) (N : ℕ)
    (hN : inp.length + T < N)
    (fl : ℕ → Fin (2 * bnd c + 1) → Bool) (ce : ℕ → ℕ → Fin (1 + c.nstk * (bnd c + 1)) → Bool)
    (h0 : fl 0 = f0Of c) (hinit : ∀ p, p < N → ce 0 p = toF (cellN (bnd c) (c.init inp).stk p))
    (hF : ∀ k, fl (k + 1) =
      FOf c (fl k) (fun j => (List.range N).any (fun p => PfOf c j (nbOf N ce k p))))
    (hG : ∀ k p, p < N → ce (k + 1) p =
      GOf c (fl k) (fun j => (List.range N).any (fun p => PfOf c j (nbOf N ce k p)))
        (nbOf N ce k p))
    (k : ℕ) (hk : T < k) : fl k ⟨2 * bnd c, by omega⟩ = b := by
  have hhalt : ∀ t, T ≤ t → c.run inp t = c.run inp T := by
    intro t ht
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
    unfold Code.run
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact iterate_step_of_pc_none _ _ hout.1 s
  have hlen : ∀ t k, ((c.run inp t).stk.getD k []).length < N := by
    intro t k
    by_cases ht : t ≤ T
    · have := len_run c inp t k
      omega
    · rw [hhalt t (by omega)]
      have := len_run c inp T k
      omega
  have hs := (sim c inp N hinp hlen fl ce h0 hinit hF hG k).2.1
  rw [hs]
  have hB : 2 ≤ bnd c := by unfold bnd; omega
  unfold toF flagN
  simp only
  rw [if_neg (by omega), if_neg (by omega)]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  show (decide ((c.run inp k').pc = none) &&
    decide (topIndex ((c.run inp k').stk.getD c.kout []) = 2)) = b
  rw [hhalt k' (by omega), hout.1, hout.2]
  cases b <;> simp [topIndex, bitCode]

theorem inp_rev (n m p : ℕ) (hp : p < n * n) :
    (((List.range (n * n)).map (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n))).map
      (fun b => cond b 1 0)).reverse.getD p 0 =
      cond (PEqualNP.UniformTemplate.adj m ((n * n - 1 - p) / n) ((n * n - 1 - p) % n)) 1 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by simpa using hp)]
  simp [List.getElem?_map, List.getElem?_range (show n * n - 1 - p < n * n by omega)]

theorem g0_init (c : Code) (n m p : ℕ) :
    g0Of c (decide (p < n * n) &&
        PEqualNP.UniformTemplate.adj m ((n * n - 1 - p) / n) ((n * n - 1 - p) % n))
      (decide (p < n * n)) =
      toF (cellN (bnd c) (c.init (((List.range (n * n)).map
        (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n))).map
          (fun b => cond b 1 0))).stk p) := by
  unfold g0Of toF
  funext i
  unfold cellN
  split
  · rfl
  show tb (((List.replicate c.nstk []).set c.kin _).getD _ []) 0 _ =
    tb (((List.replicate c.nstk []).set c.kin _).getD _ []) p _
  rw [getD_set, getD_set]
  have hrep : ∀ j, (List.replicate c.nstk ([] : List ℕ)).getD j [] = [] := fun j => by
    rw [List.getD_eq_getElem?_getD]
    cases h : (List.replicate c.nstk ([] : List ℕ))[j]? with
    | none => rfl
    | some l => rw [List.eq_of_mem_replicate (List.mem_of_getElem? h)]; rfl
  split
  · by_cases hp : p < n * n
    · simp only [hp, decide_true, if_true, Bool.true_and]
      unfold tb
      rw [inp_rev n m p hp]
      simp [hp]
    · simp only [hp, decide_false, Bool.false_eq_true, if_false]
      simp [tb, hp]
  · rw [hrep]
    simp [tb]

end PEqualNP.Outside.L_lib_25472_aux.B

namespace PEqualNP.Outside.L_lib_25472_aux

theorem thm19 : ∀ L : Language Bool, L ∈ PEqualNP.Library.P →
  ∃ (a c q ρ : ℕ) (f0 : Fin a → Bool) (g0 : Bool → Bool → Fin c → Bool) (P : Fin q → (Fin (2 * ρ + 1) → Fin c → Bool) → Bool) (F : (Fin a → Bool) → (Fin q → Bool) → Fin a → Bool) (G : (Fin a → Bool) → (Fin q → Bool) → (Fin (2 * ρ + 1) → Fin c → Bool) → Fin c → Bool) (i0 : Fin a) (e : ℕ),
  ∀ (d n m : ℕ) (fl : ℕ → Fin a → Bool) (ce : ℕ → ℕ → Fin c → Bool), e ≤ d → 2 ≤ n →
  let nb : ℕ → ℕ → Fin (2 * ρ + 1) → Fin c → Bool := fun k p j b => decide (ρ ≤ p + j.val ∧ p + j.val < n ^ d + ρ) && ce k (p + j.val - ρ) b;
  let pr : ℕ → Fin q → Bool := fun k j => (List.range (n ^ d)).any (fun p => P j (nb k p));
  fl 0 = f0 →
  (∀ p : ℕ, p < n ^ d → ce 0 p = g0 (decide (p < n * n) && PEqualNP.UniformTemplate.adj m ((n * n - 1 - p) / n) ((n * n - 1 - p) % n)) (decide (p < n * n))) →
  (∀ k : ℕ, fl (k + 1) = F (fl k) (pr k)) →
  (∀ k p : ℕ, p < n ^ d → ce (k + 1) p = G (fl k) (pr k) (nb k p)) →
  ∀ k : ℕ, n ^ e ≤ k → (fl k i0 = true ↔ (List.range (n * n)).map (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n)) ∈ L) := by
  intro L hL
  obtain ⟨f, hf, ⟨cM⟩⟩ := hL
  obtain ⟨c, d', hc⟩ :=
    PEqualNP.Outside.L_lib_25472_aux.B.compileBool cM.tm cM.inputAlphabet cM.outputAlphabet
  obtain ⟨e, he⟩ :=
    PEqualNP.Outside.L_lib_25472_aux.B.polyBound (Polynomial.C d' * cM.time + Polynomial.C d')
  refine ⟨2 * PEqualNP.Outside.L_lib_25472_aux.B.bnd c + 1,
    1 + c.nstk * (PEqualNP.Outside.L_lib_25472_aux.B.bnd c + 1),
    c.nstk * PEqualNP.Outside.L_lib_25472_aux.B.bnd c, 1,
    PEqualNP.Outside.L_lib_25472_aux.B.f0Of c, PEqualNP.Outside.L_lib_25472_aux.B.g0Of c,
    PEqualNP.Outside.L_lib_25472_aux.B.PfOf c, PEqualNP.Outside.L_lib_25472_aux.B.FOf c,
    PEqualNP.Outside.L_lib_25472_aux.B.GOf c, ⟨2 * PEqualNP.Outside.L_lib_25472_aux.B.bnd c, by omega⟩,
    e, ?_⟩
  intro d n m fl ce hed hn nb pr h0 hinit hF hG k hk
  have hrun : ∀ z : List Bool, ∃ st, st ≤ cM.time.eval z.length ∧
      (flip bind (Turing.TM2.step cM.tm.m))^[st]
        (some (Turing.initList cM.tm (z.map cM.inputAlphabet.invFun))) =
      some (Turing.haltList cM.tm [cM.outputAlphabet.invFun (f z)]) := fun z =>
    ⟨(cM.outputsFun z).steps, (cM.outputsFun z).steps_le_m, (cM.outputsFun z).evals_in_steps⟩
  obtain ⟨st, hst, hev⟩ :=
    hrun ((List.range (n * n)).map (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n)))
  have ho := hc _ _ st hev
  simp only [List.length_map, List.length_range] at hst
  have hT : d' * st + d' ≤ d' * cM.time.eval (n * n) + d' := by
    have := Nat.mul_le_mul_left d' hst
    omega
  have ho' := PEqualNP.Outside.L_lib_25472_aux.B.Code.outputsWithin_mono c _ hT _ ho
  have hbound := he n hn
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hbound
  have hNe : n ^ e ≤ n ^ d := Nat.pow_le_pow_right (by omega) hed
  have hB : 2 ≤ PEqualNP.Outside.L_lib_25472_aux.B.bnd c := by
    unfold PEqualNP.Outside.L_lib_25472_aux.B.bnd
    omega
  have hinp : ∀ x ∈ ((List.range (n * n)).map
      (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n))).map (fun b => cond b 1 0),
      x < PEqualNP.Outside.L_lib_25472_aux.B.bnd c := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨b, _, rfl⟩ := hx
    cases b <;> simp <;> omega
  have hfin := PEqualNP.Outside.L_lib_25472_aux.B.final c _ _ _ ho' hinp (n ^ d)
    (by simp only [List.length_map, List.length_range]; omega) fl ce h0
    (fun p hp => (hinit p hp).trans (PEqualNP.Outside.L_lib_25472_aux.B.g0_init c n m p)) hF hG k
    (by omega)
  rw [hfin]
  exact (hf _).symm

end PEqualNP.Outside.L_lib_25472_aux

namespace PEqualNP.Outside.L_lib_25472_aux.A
open PEqualNP.UniformTemplate

private theorem wf_mono {r D D' : ℕ} {o : Bool} (hD : D ≤ D') :
    ∀ (j : ℕ) (l : List Rule), wfAux r D o j l = true → wfAux r D' o j l = true
  | _, [], _ => rfl
  | j, rl :: rest, h => by
    simp only [wfAux, Bool.and_eq_true] at h ⊢
    refine ⟨?_, wf_mono hD (j + 1) rest h.2⟩
    have h1 := h.1
    cases rl <;> simp_all <;> omega

private theorem getRel_app (A B : List ℕ) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ A.length) :
    getRel (A ++ B) i = getRel A i := by
  unfold getRel
  rw [List.getD_append _ _ _ _ (by omega)]

private theorem grow_prv {n r m D : ℕ} (prv prv' : List ℕ)
    (hp : ∀ i, 1 ≤ i → i ≤ D → getRel prv' i = getRel prv i) :
    ∀ (j : ℕ) (cur : List ℕ) (l : List Rule), wfAux r D true j l = true →
      grow n r m prv' cur l = grow n r m prv cur l
  | _, _, [], _ => rfl
  | j, cur, rl :: rest, h => by
    simp only [wfAux, Bool.and_eq_true] at h
    have he : evalRule n r m prv' cur rl = evalRule n r m prv cur rl := by
      cases rl with
      | prev i =>
        have h1 := h.1
        simp only [decide_eq_true_eq] at h1
        exact hp i h1.1 h1.2
      | _ => rfl
    show grow n r m prv' (cur ++ [evalRule n r m prv' cur rl]) rest =
      grow n r m prv (cur ++ [evalRule n r m prv cur rl]) rest
    rw [he]
    exact grow_prv prv prv' hp (j + 1) _ rest h.2

private theorem grow_prefix (n r m : ℕ) (prv : List ℕ) :
    ∀ (cur : List ℕ) (l : List Rule), ∃ ext : List ℕ, grow n r m prv cur l = cur ++ ext
  | cur, [] => ⟨[], by simp [grow]⟩
  | cur, rl :: rest => by
    obtain ⟨ext, he⟩ := grow_prefix n r m prv (cur ++ [evalRule n r m prv cur rl]) rest
    rw [List.append_assoc] at he
    exact ⟨[evalRule n r m prv cur rl] ++ ext, he⟩

private theorem iter_length (n r m : ℕ) (T : List Rule) :
    ∀ (k : ℕ) (s : List ℕ), (iter n r m T k s).length = if k = 0 then s.length else T.length
  | 0, s => rfl
  | k + 1, s => by
    change (iter n r m T k (grow n r m s [] T)).length = _
    rw [iter_length n r m T k, grow_length]
    split <;> simp

private theorem app_step {n r m : ℕ} (T0 R : List Rule) (hwf : wfAux r T0.length true 0 T0 = true)
    (k : ℕ) (ext : List ℕ)
    (he : iter n r m (T0 ++ R) k ((T0 ++ R).map fun _ => 0) =
      iter n r m T0 k (T0.map fun _ => 0) ++ ext) :
    iter n r m (T0 ++ R) (k + 1) ((T0 ++ R).map fun _ => 0) =
      grow n r m (iter n r m T0 k (T0.map fun _ => 0) ++ ext)
        (iter n r m T0 (k + 1) (T0.map fun _ => 0)) R := by
  have hl : (iter n r m T0 k (T0.map fun _ => 0)).length = T0.length := by
    rw [iter_length]
    split <;> simp
  rw [iter_succ' n r m (T0 ++ R), iter_succ' n r m T0, he]
  show grow n r m _ [] (T0 ++ R) = _
  rw [grow_append, grow_prv (iter n r m T0 k (T0.map fun _ => 0)) _
    (fun i h1 h2 => getRel_app _ _ i h1 (by rw [hl]; exact h2)) 0 [] T0 hwf]
  rfl

private theorem iter_app {n r m : ℕ} (T0 R : List Rule) (hwf : wfAux r T0.length true 0 T0 = true) :
    ∀ k, ∃ ext, iter n r m (T0 ++ R) k ((T0 ++ R).map fun _ => 0) =
      iter n r m T0 k (T0.map fun _ => 0) ++ ext
  | 0 => ⟨R.map fun _ => 0, by simp [iter]⟩
  | k + 1 => by
    obtain ⟨ext, he⟩ := iter_app T0 R hwf k
    rw [app_step T0 R hwf k ext he]
    exact grow_prefix _ _ _ _ _ R

private theorem getRel_lt {N : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < 2 ^ N) (i : ℕ) :
    getRel l i < 2 ^ N := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[i - 1]? with
  | none => exact Nat.two_pow_pos N
  | some x => exact h x (List.mem_of_getElem? hx)

private theorem mask_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [mask_bit]
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  left
  omega

private theorem evalRule_lt {n r m : ℕ} {prv cur : List ℕ} (hp : ∀ x ∈ prv, x < 2 ^ (n ^ r))
    (hc : ∀ x ∈ cur, x < 2 ^ (n ^ r)) (rl : Rule) : evalRule n r m prv cur rl < 2 ^ (n ^ r) := by
  cases rl with
  | E a b => exact mask_lt _ _
  | eq a b => exact mask_lt _ _
  | lt a b => exact mask_lt _ _
  | and i k => exact Nat.and_lt_two_pow _ (getRel_lt hc k)
  | or i k => exact Nat.or_lt_two_pow (getRel_lt hc i) (getRel_lt hc k)
  | ex a i => exact mask_lt _ _
  | not i => exact Nat.xor_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) (getRel_lt hc i)
  | prev i => exact getRel_lt hp i

private theorem grow_lt {n r m : ℕ} {prv : List ℕ} (hp : ∀ x ∈ prv, x < 2 ^ (n ^ r)) :
    ∀ (cur : List ℕ) (l : List Rule), (∀ x ∈ cur, x < 2 ^ (n ^ r)) →
      ∀ x ∈ grow n r m prv cur l, x < 2 ^ (n ^ r)
  | cur, [], hc => hc
  | cur, rl :: rest, hc => grow_lt hp (cur ++ [evalRule n r m prv cur rl]) rest (fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact hc x h
      · rw [List.mem_singleton.mp h]
        exact evalRule_lt hp hc rl)

private theorem iter_lt (n r m : ℕ) (T : List Rule) :
    ∀ (k : ℕ) (s : List ℕ), (∀ x ∈ s, x < 2 ^ (n ^ r)) → ∀ x ∈ iter n r m T k s, x < 2 ^ (n ^ r)
  | 0, _, h => h
  | k + 1, s, h => iter_lt n r m T k _ (grow_lt h [] T (by simp))

private theorem mask_self {N x : ℕ} (hx : x < 2 ^ N) : maskOf N (fun t => x.testBit t) = x := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [mask_bit]
  by_cases ht : t < N
  · rw [decide_eq_true ht, Bool.true_and]
  · rw [decide_eq_false ht, Bool.false_and]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

private def nge2 : Fm := .ex 0 (.neg (.eq 0 1))

private theorem nge2_truth {n m : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (t : ℕ) :
    truth n m σ nge2 t = decide (2 ≤ n) := by
  show (List.range n).any (fun v => !decide (dig n (setDig n t (0 + 1) v) (0 + 1) =
    dig n (setDig n t (0 + 1) v) (1 + 1))) = decide (2 ≤ n)
  have hd : ∀ v, v < n → dig n (setDig n t (0 + 1) v) (0 + 1) = v ∧
      dig n (setDig n t (0 + 1) v) (1 + 1) = dig n t (1 + 1) := fun v hv =>
    ⟨by rw [dig_set hn hv, if_pos rfl], by rw [dig_set hn hv, if_neg (by omega)]⟩
  have hl := digit_lt hn t (1 + 1)
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [List.mem_range] at hv
    rw [(hd v hv).1, (hd v hv).2] at h
    have hne : v ≠ dig n t (1 + 1) := by
      intro he
      rw [he] at h
      simp at h
    omega
  · intro h2
    by_cases hz : dig n t (1 + 1) = 0
    · refine ⟨1, List.mem_range.mpr (by omega), ?_⟩
      rw [(hd 1 (by omega)).1, (hd 1 (by omega)).2, hz]
      rfl
    · refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
      rw [(hd 0 (by omega)).1, (hd 0 (by omega)).2, decide_eq_false (fun h => hz h.symm)]
      rfl

private def outF (j : ℕ) (b : Bool) : Fm :=
  boolFn 2 (fun v => if v 1 = true then v 0 else b) (fun i => if i = 0 then .rel j else nge2)

private theorem outF_truth {n m j : ℕ} {σ : ℕ → ℕ → Bool} (hn : 0 < n) (b : Bool) (t : ℕ) :
    truth n m σ (outF j b) t = if 2 ≤ n then σ j t else b := by
  unfold outF
  rw [boolFn_truth]
  simp only [show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega, if_true, if_pos rfl,
    show ¬ (1 : ℕ) = 0 by omega, if_false, truth, nge2_truth hn]
  by_cases h : 2 ≤ n <;> simp [h]

private theorem outF_valid {r K j : ℕ} (hr : 2 ≤ r) (hj1 : 1 ≤ j) (hjK : j ≤ K) (b : Bool) :
    valid r K (outF j b) := by
  unfold outF
  refine boolFn_valid (by omega) _ _ _ fun i _ => ?_
  split
  · exact ⟨hj1, hjK⟩
  · exact ⟨by omega, by omega, by omega⟩

private def runC (a c q ρ d n m : ℕ) (f0 : Fin a → Bool) (g0 : Bool → Bool → Fin c → Bool)
    (P : Fin q → (Fin (2 * ρ + 1) → Fin c → Bool) → Bool)
    (F : (Fin a → Bool) → (Fin q → Bool) → Fin a → Bool)
    (G : (Fin a → Bool) → (Fin q → Bool) → (Fin (2 * ρ + 1) → Fin c → Bool) → Fin c → Bool) :
    ℕ → (Fin a → Bool) × (ℕ → Fin c → Bool)
  | 0 => (f0, fun p => g0 (decide (p < n * n) &&
      adj m ((n * n - 1 - p) / n) ((n * n - 1 - p) % n)) (decide (p < n * n)))
  | k + 1 =>
    ((F (runC a c q ρ d n m f0 g0 P F G k).1 (fun j => (List.range (n ^ d)).any (fun p =>
        P j (fun j' b => decide (ρ ≤ p + j'.val ∧ p + j'.val < n ^ d + ρ) &&
          (runC a c q ρ d n m f0 g0 P F G k).2 (p + j'.val - ρ) b)))),
      fun p => G (runC a c q ρ d n m f0 g0 P F G k).1 (fun j => (List.range (n ^ d)).any (fun p =>
        P j (fun j' b => decide (ρ ≤ p + j'.val ∧ p + j'.val < n ^ d + ρ) &&
          (runC a c q ρ d n m f0 g0 P F G k).2 (p + j'.val - ρ) b)))
        (fun j' b => decide (ρ ≤ p + j'.val ∧ p + j'.val < n ^ d + ρ) &&
          (runC a c q ρ d n m f0 g0 P F G k).2 (p + j'.val - ρ) b))

private theorem glue (L : Language Bool) (a c q ρ : ℕ) (f0 : Fin a → Bool)
    (g0 : Bool → Bool → Fin c → Bool) (P : Fin q → (Fin (2 * ρ + 1) → Fin c → Bool) → Bool)
    (F : (Fin a → Bool) → (Fin q → Bool) → Fin a → Bool)
    (G : (Fin a → Bool) → (Fin q → Bool) → (Fin (2 * ρ + 1) → Fin c → Bool) → Fin c → Bool)
    (i0 : Fin a) (e : ℕ) (b : Bool) (hb : b = true ↔ [false] ∈ L)
    (H : ∀ d n m : ℕ, e ≤ d → 2 ≤ n → ∀ k : ℕ, n ^ e ≤ k →
      ((runC a c q ρ d n m f0 g0 P F G k).1 i0 = true ↔
        (List.range (n * n)).map (fun i => adj m (i / n) (i % n)) ∈ L)) :
    ∃ (r : ℕ) (T : List Rule), WellFormed r true T = true ∧
      ∀ n m : ℕ, 1 ≤ n → (answer n r m T = true ↔
        (List.range (n * n)).map (fun i => adj m (i / n) (i % n)) ∈ L) := by
  have hd : 2 ≤ e + 2 := by omega
  let fs := fsOf a c q (e + 2) ρ P F G f0 g0
  let T0 := tmpl fs
  let j := resPos (fs.length + 2) fs i0.val
  let R := rules T0.length (outF j b)
  have hwf0 : WellFormed (2 * (e + 2) + 1) true T0 = true :=
    tmpl_wf (by omega) _ (fsOf_valid hd le_rfl P F G f0 g0)
  have hwf0' : wfAux (2 * (e + 2) + 1) T0.length true 0 T0 = true := by
    unfold WellFormed at hwf0
    exact (Bool.and_eq_true _ _).mp hwf0 |>.2
  have hfsl : fs.length = a + c := fsOf_length a c q (e + 2) ρ P F G f0 g0
  have hj := resPos_bounds fs i0.val (by rw [hfsl]; omega)
  have hR : R.length = size (outF j b) := rules_length _ _
  refine ⟨2 * (e + 2) + 1, T0 ++ R, ?_, fun n m hn => ?_⟩
  · unfold WellFormed
    rw [Bool.and_eq_true]
    refine ⟨by simp [T0, tmpl], ?_⟩
    rw [wf_append, Bool.and_eq_true, Nat.zero_add]
    refine ⟨wf_mono (by simp) 0 T0 hwf0', rules_wf _ le_rfl ?_⟩
    exact outF_valid (by omega) hj.1 hj.2 b
  · have hn0 : 0 < n := by omega
    have hT0 : 2 ≤ T0.length := by simp only [T0, tmpl, List.length_cons]; omega
    have hTR : 2 ≤ (T0 ++ R).length := by rw [List.length_append]; omega
    obtain ⟨K, hK⟩ : ∃ K, (T0 ++ R).length * n ^ (2 * (e + 2) + 1) = K + 1 :=
      ⟨(T0 ++ R).length * n ^ (2 * (e + 2) + 1) - 1,
        (Nat.sub_add_cancel (Nat.mul_pos (by omega) (pow_pos hn0 _))).symm⟩
    have hKe : n ^ e ≤ K := by
      have h1 : n ^ e ≤ n ^ (2 * (e + 2) + 1) := Nat.pow_le_pow_right hn0 (by omega)
      have h2 := hTR
      have h3 : 1 ≤ n ^ (2 * (e + 2) + 1) := Nat.one_le_pow _ _ hn0
      nlinarith
    obtain ⟨ext, he⟩ := iter_app (n := n) (m := m) T0 R hwf0' K
    have hstep := app_step (n := n) (m := m) T0 R hwf0' K ext he
    let cur := iter n (2 * (e + 2) + 1) m T0 (K + 1) (T0.map fun _ => 0)
    have hcl : cur.length = T0.length := by
      show (iter n (2 * (e + 2) + 1) m T0 (K + 1) (T0.map fun _ => 0)).length = _
      rw [iter_length]
      simp
    have hcb : ∀ x ∈ cur, x < 2 ^ (n ^ (2 * (e + 2) + 1)) :=
      iter_lt n _ m T0 (K + 1) _ (fun x hx => by
        simp only [List.mem_map] at hx
        obtain ⟨_, _, rfl⟩ := hx
        exact Nat.two_pow_pos _)
    have hval := rules_eval (outF j b) (prv := iter n (2 * (e + 2) + 1) m T0 K (T0.map fun _ => 0) ++ ext)
      (σ := fun i t => (getRel cur i).testBit t) (K := T0.length) (m := m) (r := 2 * (e + 2) + 1)
      (cur := cur) hn0 (by omega)
      (outF_valid (by omega) hj.1 hj.2 b)
      (fun i _ _ => (mask_self (getRel_lt hcb i)).symm)
    rw [hcl] at hval
    have htr : truth n m (fun i t => (getRel cur i).testBit t) (outF j b) =
        fun t => if 2 ≤ n then (getRel cur j).testBit t else b := funext (outF_truth hn0 b)
    have hans : answer n (2 * (e + 2) + 1) m (T0 ++ R) =
        (maskOf (n ^ (2 * (e + 2) + 1)) (fun t => if 2 ≤ n then (getRel cur j).testBit t else b) ==
          2 ^ (n ^ (2 * (e + 2) + 1)) - 1) := by
      show (getRel (iter n (2 * (e + 2) + 1) m (T0 ++ R)
        ((T0 ++ R).length * n ^ (2 * (e + 2) + 1)) ((T0 ++ R).map fun _ => 0)) (T0 ++ R).length ==
          2 ^ (n ^ (2 * (e + 2) + 1)) - 1) = _
      rw [hK, hstep, List.length_append, hR, hval, htr]
    rw [hans]
    have hfull : 2 ^ (n ^ (2 * (e + 2) + 1)) - 1 ≠ 0 := by
      have : 2 ≤ 2 ^ (n ^ (2 * (e + 2) + 1)) :=
        calc (2 : ℕ) = 2 ^ 1 := by norm_num
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ hn0)
      omega
    by_cases h2 : 2 ≤ n
    · simp only [h2, if_true]
      rw [mask_self (getRel_lt hcb j)]
      have hflag := (main_aux a c q ρ f0 g0 P F G (e + 2) hd n m
        (fun k => (runC a c q ρ (e + 2) n m f0 g0 P F G k).1)
        (fun k => (runC a c q ρ (e + 2) n m f0 g0 P F G k).2) hn rfl (fun _ _ => rfl)
        (fun _ => rfl) (fun _ _ _ => rfl) K).1 i0
      rw [← H (e + 2) n m (by omega) h2 K hKe]
      show (getRel cur j == _) = true ↔ _
      rw [hflag]
      by_cases hf : (runC a c q ρ (e + 2) n m f0 g0 P F G K).1 i0 = true
      · rw [if_pos hf]
        simp [hf]
      · rw [if_neg hf]
        simp [hf, Ne.symm hfull]
    · have h1 : n = 1 := by omega
      simp only [h2, if_false]
      rw [mask_const]
      have hw : (List.range (n * n)).map (fun i => adj m (i / n) (i % n)) = [false] := by
        subst h1
        simp [adj]
      rw [hw, ← hb]
      cases b
      · simp [Ne.symm hfull]
      · simp

end PEqualNP.Outside.L_lib_25472_aux.A

theorem PEqualNP.Outside.L_lib_25472 : ∀ L : Language Bool, L ∈ PEqualNP.Library.P →
  ∃ (r : ℕ) (T : List PEqualNP.UniformTemplate.Rule), PEqualNP.UniformTemplate.WellFormed r true T = true ∧
  ∀ n m : ℕ, 1 ≤ n → (PEqualNP.UniformTemplate.answer n r m T = true ↔ (List.range (n * n)).map (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n)) ∈ L) := by
  classical
  intro L hL
  obtain ⟨a, c, q, ρ, f0, g0, P, F, G, i0, e, H19⟩ := PEqualNP.Outside.L_lib_25472_aux.thm19 L hL
  exact PEqualNP.Outside.L_lib_25472_aux.A.glue L a c q ρ f0 g0 P F G i0 e (decide ([false] ∈ L))
    (by simp) (fun d n m hed hn k hk => H19 d n m
      (fun k => (PEqualNP.Outside.L_lib_25472_aux.A.runC a c q ρ d n m f0 g0 P F G k).1)
      (fun k => (PEqualNP.Outside.L_lib_25472_aux.A.runC a c q ρ d n m f0 g0 P F G k).2)
      hed hn rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) k hk)
