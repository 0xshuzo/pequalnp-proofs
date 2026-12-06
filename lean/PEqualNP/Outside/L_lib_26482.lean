import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26482 : let N : List (List ℕ) := [[1, 5, 7], [4, 7], [3, 9], [0, 11], [2, 3], [1, 6], [1, 4], [4, 8], [2, 4], [3, 10], [0, 3], [0, 1]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N

  refine ⟨fun i => [0, 7, 8, 2, 9, 10].getD (i % 6) 0,
          fun i => [4, 3, 11, 1].getD (i % 4) 0, rfl, rfl, ?_, ?_⟩
  · intro i
    have h6 : (i + 1) % 6 = (i % 6 + 1) % 6 := by omega
    have h4 : (i + 1) % 4 = (i % 4 + 1) % 4 := by omega
    have a6 : i % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have a4 : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
    simp only [h6, h4]
    constructor
    · interval_cases (i % 6) <;> decide
    · interval_cases (i % 4) <;> decide
  · intro i j
    have a6 : i % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have a4 : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
    show [0, 7, 8, 2, 9, 10].getD (i % 6) 0 ≠ [4, 3, 11, 1].getD (j % 4) 0
    interval_cases (i % 6) <;> interval_cases (j % 4) <;> decide
