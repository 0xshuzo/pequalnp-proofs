import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26426 : (let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4, 5], [4, 5], [5, 6], [6, 7], [7, 8], [0, 8], [0, 1]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  refine ⟨fun i => ([0, 2, 5, 7] : List ℕ).getD (i % 4) 0,
    fun i => ([3, 4, 6, 8, 1] : List ℕ).getD (i % 5) 0, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro i
    constructor
    · have h4 : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
      rcases h4 with h4 | h4 | h4 | h4
      · have h5 : (i + 1) % 4 = 1 := by omega
        simp [h4, h5]
      · have h5 : (i + 1) % 4 = 2 := by omega
        simp [h4, h5]
      · have h5 : (i + 1) % 4 = 3 := by omega
        simp [h4, h5]
      · have h5 : (i + 1) % 4 = 0 := by omega
        simp [h4, h5]
    · have h5 : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
      rcases h5 with h5 | h5 | h5 | h5 | h5
      · have h6 : (i + 1) % 5 = 1 := by omega
        simp [h5, h6]
      · have h6 : (i + 1) % 5 = 2 := by omega
        simp [h5, h6]
      · have h6 : (i + 1) % 5 = 3 := by omega
        simp [h5, h6]
      · have h6 : (i + 1) % 5 = 4 := by omega
        simp [h5, h6]
      · have h6 : (i + 1) % 5 = 0 := by omega
        simp [h5, h6]
  · intro i j
    have h4 : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have h5 : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
    rcases h4 with h4 | h4 | h4 | h4 <;>
    rcases h5 with h5 | h5 | h5 | h5 | h5 <;>
    simp [h4, h5]
