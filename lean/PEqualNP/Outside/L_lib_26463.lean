import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26463 : (
  let N : List (List ℕ) := [[1, 2, 3], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [0, 8], [0, 1]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N

  have hp : ∀ r < 4, [0, 3, 5, 7].getD ((r + 1) % 4) 0 ∈ N.getD ([0, 3, 5, 7].getD r 0) [] := by decide
  have hq : ∀ r < 5, [4, 6, 8, 1, 2].getD ((r + 1) % 5) 0 ∈ N.getD ([4, 6, 8, 1, 2].getD r 0) [] := by decide
  have hd : ∀ r < 4, ∀ s < 5, [0, 3, 5, 7].getD r 0 ≠ [4, 6, 8, 1, 2].getD s 0 := by decide
  refine ⟨fun i => [0, 3, 5, 7].getD (i % 4) 0, fun i => [4, 6, 8, 1, 2].getD (i % 5) 0, rfl, rfl, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · have e : (i + 1) % 4 = (i % 4 + 1) % 4 := by omega
      show [0, 3, 5, 7].getD ((i + 1) % 4) 0 ∈ N.getD ([0, 3, 5, 7].getD (i % 4) 0) []
      rw [e]; exact hp (i % 4) (Nat.mod_lt _ (by norm_num))
    · have e : (i + 1) % 5 = (i % 5 + 1) % 5 := by omega
      show [4, 6, 8, 1, 2].getD ((i + 1) % 5) 0 ∈ N.getD ([4, 6, 8, 1, 2].getD (i % 5) 0) []
      rw [e]; exact hq (i % 5) (Nat.mod_lt _ (by norm_num))
  · intro i j
    exact hd (i % 4) (Nat.mod_lt _ (by norm_num)) (j % 5) (Nat.mod_lt _ (by norm_num))
