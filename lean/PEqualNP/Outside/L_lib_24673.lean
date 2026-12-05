import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24673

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

def T : List Rule := [Rule.E 1 2, Rule.E 1 3, Rule.E 1 4, Rule.E 2 3, Rule.E 2 4, Rule.E 3 4,
  Rule.and 1 2, Rule.and 3 7, Rule.and 4 8, Rule.and 5 9, Rule.and 6 10, Rule.not 11]

theorem round_indep (n m : ℕ) (p q : List ℕ) : PEqualNP.UniformTemplate.round n 4 m T p = PEqualNP.UniformTemplate.round n 4 m T q := by
  simp [PEqualNP.UniformTemplate.round, T, evalRule]

theorem iter_eq (n m k : ℕ) (hk : 1 ≤ k) (s : List ℕ) : iter n 4 m T k s = PEqualNP.UniformTemplate.round n 4 m T [] := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    rw [iter]
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0; rw [iter]; exact round_indep n m s []
    · rw [ih hpos]

theorem rel11 (n m : ℕ) : getRel (PEqualNP.UniformTemplate.round n 4 m T []) 11 =
    maskOf (n ^ 4) (fun t => adj m (dig n t 3) (dig n t 4)) &&&
    (maskOf (n ^ 4) (fun t => adj m (dig n t 2) (dig n t 4)) &&&
    (maskOf (n ^ 4) (fun t => adj m (dig n t 2) (dig n t 3)) &&&
    (maskOf (n ^ 4) (fun t => adj m (dig n t 1) (dig n t 4)) &&&
    (maskOf (n ^ 4) (fun t => adj m (dig n t 1) (dig n t 2)) &&&
      maskOf (n ^ 4) (fun t => adj m (dig n t 1) (dig n t 3)))))) := by
  simp [PEqualNP.UniformTemplate.round, T, evalRule, getRel]

end PEqualNP.Outside.L_lib_24673

theorem PEqualNP.Outside.L_lib_24673 : (
  ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.E 1 4, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.E 2 4, PEqualNP.UniformTemplate.Rule.E 3 4, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.and 3 7, PEqualNP.UniformTemplate.Rule.and 4 8, PEqualNP.UniformTemplate.Rule.and 5 9, PEqualNP.UniformTemplate.Rule.and 6 10, PEqualNP.UniformTemplate.Rule.not 11]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 4 m T k (T.map fun _ => 0)
    ∀ t : ℕ, t < n ^ 4 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 11) t = true ↔
        PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 1) (PEqualNP.UniformTemplate.dig n t 2) = true ∧ PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 1) (PEqualNP.UniformTemplate.dig n t 3) = true ∧ PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 1) (PEqualNP.UniformTemplate.dig n t 4) = true ∧ PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 2) (PEqualNP.UniformTemplate.dig n t 3) = true ∧ PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 2) (PEqualNP.UniformTemplate.dig n t 4) = true ∧ PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 3) (PEqualNP.UniformTemplate.dig n t 4) = true)
  ) := by
  intro n m k hn hk T' s t ht
  show (Nat.testBit (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 4 m PEqualNP.Outside.L_lib_24673.T k
    (PEqualNP.Outside.L_lib_24673.T.map fun _ => 0)) 11) t = true ↔ _)
  rw [PEqualNP.Outside.L_lib_24673.iter_eq n m k hk, PEqualNP.Outside.L_lib_24673.rel11]
  simp only [Nat.testBit_and, PEqualNP.Outside.L_lib_24673.testBit_maskOf, ht, decide_true,
    Bool.true_and, Bool.and_eq_true]
  tauto
