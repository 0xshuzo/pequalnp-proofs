import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26438 : (
  let N : List (List ℕ) := [[2, 5, 8, 9], [2, 3, 4], [3, 5], [4, 6], [0, 7], [6, 8], [7, 9], [0, 10], [1, 9], [1, 10], [0, 1]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N
  refine ⟨fun i => [0, 9, 10].getD (i % 3) 0, fun i => [1, 2, 5, 8].getD (i % 4) 0, rfl, rfl, ?_, ?_⟩
  · intro i
    constructor
    · have h : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have h2 : (i + 1) % 3 = (i % 3 + 1) % 3 := by omega
      simp only [h2]
      interval_cases (i % 3) <;> simp [N]
    · have h : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
      have h2 : (i + 1) % 4 = (i % 4 + 1) % 4 := by omega
      simp only [h2]
      interval_cases (i % 4) <;> simp [N]
  · intro i j
    show [0, 9, 10].getD (i % 3) 0 ≠ [1, 2, 5, 8].getD (j % 4) 0
    have h : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have h' : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases (i % 3) <;> interval_cases (j % 4) <;> simp
