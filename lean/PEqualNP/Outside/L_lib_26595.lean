import Mathlib
import PEqualNP.Defs


theorem PEqualNP.Outside.L_lib_26595 : (
  let N : List (List ℕ) := [[1, 2, 4], [2, 5], [1, 5], [1, 2, 4], [1, 2], [0, 1, 2, 3, 4]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intros; simp_all; grind
