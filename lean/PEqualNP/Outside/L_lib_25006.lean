import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25006

open PEqualNP.UniformTemplate

theorem maskOf_succ (N : ℕ) (p : ℕ → Bool) :
    maskOf (N + 1) p = if p N then maskOf N p ||| (1 <<< N) else maskOf N p := by
  unfold maskOf
  rw [List.range_succ, List.foldl_append]
  rfl

theorem testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    rw [maskOf_succ]
    by_cases hp : p N
    · rw [if_pos hp, Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        have h4 : N ≠ t := by omega
        simp [h1, h3, h4]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · rw [if_neg hp, ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

theorem foldl_length (n r m : ℕ) (prv : List ℕ) (B : List Rule) (cur : List ℕ) :
    (B.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur).length = cur.length + B.length := by
  induction B generalizing cur with
  | nil => simp
  | cons b B ih =>
    rw [List.foldl_cons, ih]
    simp
    omega

theorem foldl_getD (n r m : ℕ) (prv : List ℕ) (B : List Rule) (cur : List ℕ) (i : ℕ) (h : i < cur.length) :
    (B.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur).getD i 0 = cur.getD i 0 := by
  induction B generalizing cur with
  | nil => rfl
  | cons b B ih =>
    rw [List.foldl_cons, ih _ (by simp; omega)]
    exact List.getD_append _ _ _ _ h

theorem round_length (n r m : ℕ) (prv : List ℕ) (A : List Rule) :
    (PEqualNP.UniformTemplate.round n r m A prv).length = A.length := by
  unfold PEqualNP.UniformTemplate.round
  rw [foldl_length]
  simp

theorem getRel_round_mid (n r m : ℕ) (prv : List ℕ) (A B : List Rule) (rl : Rule) :
    getRel (PEqualNP.UniformTemplate.round n r m (A ++ rl :: B) prv) (A.length + 1) = evalRule n r m prv (PEqualNP.UniformTemplate.round n r m A prv) rl := by
  have hl := round_length n r m prv A
  unfold getRel
  unfold PEqualNP.UniformTemplate.round at hl ⊢
  rw [List.foldl_append, List.foldl_cons, foldl_getD _ _ _ _ _ _ _ (by simp [hl])]
  rw [Nat.add_sub_cancel, ← hl]
  simp
theorem getRel_snoc_last (l : List ℕ) (x j : ℕ) (h : j = l.length + 1) : getRel (l ++ [x]) j = x := by
  subst h
  unfold getRel
  simp

theorem getRel_snoc_lt (l : List ℕ) (x j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ l.length) :
    getRel (l ++ [x]) j = getRel l j := by
  unfold getRel
  exact List.getD_append _ _ _ _ (by omega)

theorem getRel_lt (N : ℕ) (l : List ℕ) (h : ∀ x ∈ l, x < 2 ^ N) (j : ℕ) : getRel l j < 2 ^ N := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases hj : l[j - 1]? with
  | none => simpa using Nat.two_pow_pos N
  | some v => simpa using h v (List.mem_of_getElem? hj)

theorem maskOf_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_maskOf]
  have h3 : ¬ i < N := by omega
  simp [h3]

theorem evalRule_lt (n r m : ℕ) (prv cur : List ℕ) (hp : ∀ x ∈ prv, x < 2 ^ (n ^ r))
    (hc : ∀ x ∈ cur, x < 2 ^ (n ^ r)) (rl : Rule) : evalRule n r m prv cur rl < 2 ^ (n ^ r) := by
  cases rl with
  | E a b => exact maskOf_lt _ _
  | eq a b => exact maskOf_lt _ _
  | lt a b => exact maskOf_lt _ _
  | and i k => exact Nat.and_lt_two_pow _ (getRel_lt _ _ hc _)
  | or i k => exact Nat.or_lt_two_pow (getRel_lt _ _ hc _) (getRel_lt _ _ hc _)
  | not i => exact Nat.xor_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) (getRel_lt _ _ hc _)
  | ex a i => exact maskOf_lt _ _
  | prev i => exact getRel_lt _ _ hp _

theorem foldl_lt (n r m : ℕ) (prv : List ℕ) (hp : ∀ x ∈ prv, x < 2 ^ (n ^ r)) (B : List Rule) (cur : List ℕ)
    (hc : ∀ x ∈ cur, x < 2 ^ (n ^ r)) :
    ∀ x ∈ B.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur, x < 2 ^ (n ^ r) := by
  induction B generalizing cur with
  | nil => exact hc
  | cons b B ih =>
    rw [List.foldl_cons]
    apply ih
    intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hc x hx
    · exact evalRule_lt n r m prv cur hp hc b

theorem round_append (n r m : ℕ) (prv : List ℕ) (A B : List Rule) :
    PEqualNP.UniformTemplate.round n r m (A ++ B) prv = B.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) (PEqualNP.UniformTemplate.round n r m A prv) := by
  unfold PEqualNP.UniformTemplate.round
  rw [List.foldl_append]

theorem deMorgan1 (N x y : ℕ) (hx : x < 2 ^ N) (hy : y < 2 ^ N) :
    (2 ^ N - 1) ^^^ (x &&& y) = ((2 ^ N - 1) ^^^ x) ||| ((2 ^ N - 1) ^^^ y) := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one]
  by_cases ht : t < N
  · simp only [ht, decide_true]
    cases x.testBit t <;> cases y.testBit t <;> rfl
  · have hx' : x.testBit t = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hy' : y.testBit t = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [hx', hy']
    simp

theorem deMorgan2 (N x y : ℕ) (hx : x < 2 ^ N) (hy : y < 2 ^ N) :
    (2 ^ N - 1) ^^^ (x ||| y) = ((2 ^ N - 1) ^^^ x) &&& ((2 ^ N - 1) ^^^ y) := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one]
  by_cases ht : t < N
  · simp only [ht, decide_true]
    cases x.testBit t <;> cases y.testBit t <;> rfl
  · have hx' : x.testBit t = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hy' : y.testBit t = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [hx', hy']
    simp

theorem getRel_snoc_succ (l : List ℕ) (x j : ℕ) :
    getRel (l ++ [x]) (j + 1) = if j = l.length then x else getRel l (j + 1) := by
  unfold getRel
  simp only [Nat.add_sub_cancel]
  by_cases h : j = l.length
  · subst h
    simp
  · rw [if_neg h]
    by_cases h2 : j < l.length
    · exact List.getD_append _ _ _ _ h2
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

end PEqualNP.Outside.L_lib_25006

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_25006 in
theorem PEqualNP.Outside.L_lib_25006 : (∀ (n r m i k : ℕ) (A : List PEqualNP.UniformTemplate.Rule) (prv : List ℕ),
  (∀ x ∈ prv, x < 2 ^ (n ^ r)) → 1 ≤ i → i ≤ A.length → 1 ≤ k → k ≤ A.length →
  let L : ℕ := A.length;
  let s : List ℕ := PEqualNP.UniformTemplate.round n r m (A ++ [PEqualNP.UniformTemplate.Rule.and i k, PEqualNP.UniformTemplate.Rule.not (L + 1), PEqualNP.UniformTemplate.Rule.not i, PEqualNP.UniformTemplate.Rule.not k, PEqualNP.UniformTemplate.Rule.or (L + 3) (L + 4)]) prv;
  let s' : List ℕ := PEqualNP.UniformTemplate.round n r m (A ++ [PEqualNP.UniformTemplate.Rule.or i k, PEqualNP.UniformTemplate.Rule.not (L + 1), PEqualNP.UniformTemplate.Rule.not i, PEqualNP.UniformTemplate.Rule.not k, PEqualNP.UniformTemplate.Rule.and (L + 3) (L + 4)]) prv;
  PEqualNP.UniformTemplate.getRel s (L + 2) = PEqualNP.UniformTemplate.getRel s (L + 5) ∧ PEqualNP.UniformTemplate.getRel s' (L + 2) = PEqualNP.UniformTemplate.getRel s' (L + 5)) := by
  intro n r m i k A prv hp hi1 hi2 hk1 hk2 L s s'
  have hl : (PEqualNP.UniformTemplate.round n r m A prv).length = A.length := round_length n r m prv A
  have hb : ∀ x ∈ PEqualNP.UniformTemplate.round n r m A prv, x < 2 ^ (n ^ r) := foldl_lt n r m prv hp A [] (by simp)
  have hx := getRel_lt _ _ hb i
  have hy := getRel_lt _ _ hb k
  simp only [L, s, s', round_append, List.foldl_cons, List.foldl_nil, evalRule]
  rw [← hl] at hi2 hk2 ⊢
  generalize PEqualNP.UniformTemplate.round n r m A prv = c0 at hi2 hk2 hx hy ⊢
  simp (disch := (try simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil]); omega) only [getRel_snoc_lt, getRel_snoc_succ, List.length_append, List.length_singleton, List.length_cons, List.length_nil, if_pos, if_neg, if_true, eq_self_iff_true]
  exact ⟨deMorgan1 _ _ _ hx hy, deMorgan2 _ _ _ hx hy⟩
