import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26432 : let N : List (List ℕ) := [[2, 6, 7], [2, 3, 4, 5], [3, 6], [4, 7], [5, 8], [0, 9], [1, 7], [1, 8], [1, 9], [0, 1]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  refine ⟨fun i => [0, 7, 8, 9].getD (i % 4) 0, fun j => [1, 2, 6].getD (j % 3) 0,
    rfl, rfl, ?_, ?_⟩
  · intro i
    have h4 : (i + 1) % 4 = (i % 4 + 1) % 4 := Nat.add_mod _ _ _
    have h3 : (i + 1) % 3 = (i % 3 + 1) % 3 := Nat.add_mod _ _ _
    have a4 := Nat.mod_lt i (show 0 < 4 by norm_num)
    have a3 := Nat.mod_lt i (show 0 < 3 by norm_num)
    simp only [h4, h3]
    constructor
    · interval_cases (i % 4) <;> decide
    · interval_cases (i % 3) <;> decide
  · intro i j
    show [0, 7, 8, 9].getD (i % 4) 0 ≠ [1, 2, 6].getD (j % 3) 0
    have a4 := Nat.mod_lt i (show 0 < 4 by norm_num)
    have a3 := Nat.mod_lt j (show 0 < 3 by norm_num)
    interval_cases (i % 4) <;> interval_cases (j % 3) <;> decide
