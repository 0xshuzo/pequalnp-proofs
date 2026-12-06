import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26555 : (
  let N : List (List ℕ) := [[1, 4, 7], [3, 5], [1, 3, 4], [0, 6], [5, 7], [6, 8], [0, 9], [2, 8], [2, 9], [0, 2]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N

  have hp : ∀ r < 3, [0, 1, 3].getD ((r + 1) % 3) 0 ∈ N.getD ([0, 1, 3].getD r 0) [] := by decide
  have hq : ∀ r < 3, [2, 4, 7].getD ((r + 1) % 3) 0 ∈ N.getD ([2, 4, 7].getD r 0) [] := by decide
  have hd : ∀ r < 3, ∀ s < 3, [0, 1, 3].getD r 0 ≠ [2, 4, 7].getD s 0 := by decide
  refine ⟨fun i => [0, 1, 3].getD (i % 3) 0, fun i => [2, 4, 7].getD (i % 3) 0, rfl, rfl, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · have e : (i + 1) % 3 = (i % 3 + 1) % 3 := by omega
      show [0, 1, 3].getD ((i + 1) % 3) 0 ∈ N.getD ([0, 1, 3].getD (i % 3) 0) []
      rw [e]; exact hp (i % 3) (Nat.mod_lt _ (by norm_num))
    · have e : (i + 1) % 3 = (i % 3 + 1) % 3 := by omega
      show [2, 4, 7].getD ((i + 1) % 3) 0 ∈ N.getD ([2, 4, 7].getD (i % 3) 0) []
      rw [e]; exact hq (i % 3) (Nat.mod_lt _ (by norm_num))
  · intro i j
    exact hd (i % 3) (Nat.mod_lt _ (by norm_num)) (j % 3) (Nat.mod_lt _ (by norm_num))
