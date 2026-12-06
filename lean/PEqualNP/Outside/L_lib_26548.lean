import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26548 : (let N : List (List ℕ) := [[1, 2, 3], [2, 3, 4], [3, 4, 5], [4, 5, 6], [5, 6, 7], [6, 7, 8], [7, 8, 9], [8, 9, 10], [0, 9, 10], [0, 1, 10], [0, 1, 2]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  refine ⟨fun i => [0, 3, 6, 9].getD (i % 4) 0, fun i => [4, 7, 10, 1].getD (i % 4) 0,
    by decide, by decide, ?_, ?_⟩
  · intro i
    dsimp only
    have h : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases h with h | h | h | h
    · have h2 : (i + 1) % 4 = 1 := by omega
      rw [h, h2]
      exact ⟨by decide, by decide⟩
    · have h2 : (i + 1) % 4 = 2 := by omega
      rw [h, h2]
      exact ⟨by decide, by decide⟩
    · have h2 : (i + 1) % 4 = 3 := by omega
      rw [h, h2]
      exact ⟨by decide, by decide⟩
    · have h2 : (i + 1) % 4 = 0 := by omega
      rw [h, h2]
      exact ⟨by decide, by decide⟩
  · intro i j
    dsimp only
    have hi : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hj : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hi with hi | hi | hi | hi <;> rcases hj with hj | hj | hj | hj <;>
      rw [hi, hj] <;> decide
