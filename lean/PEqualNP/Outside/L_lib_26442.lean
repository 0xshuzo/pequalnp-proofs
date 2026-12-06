import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26442 : (
  let N : List (List ℕ) := [[2, 5, 9], [2, 3], [3, 5], [4, 6], [0, 7], [6, 8], [7, 9], [0, 10], [1, 9], [1, 10], [0, 1]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  have aP : ∀ k, k < 3 → ([0, 9, 10] : List ℕ).getD (if k + 1 < 3 then k + 1 else 0) 0 ∈ ([[2, 5, 9], [2, 3], [3, 5], [4, 6], [0, 7], [6, 8], [7, 9], [0, 10], [1, 9], [1, 10], [0, 1]] : List (List ℕ)).getD (([0, 9, 10] : List ℕ).getD k 0) [] := by decide
  have aQ : ∀ k, k < 4 → ([1, 2, 5, 8] : List ℕ).getD (if k + 1 < 4 then k + 1 else 0) 0 ∈ ([[2, 5, 9], [2, 3], [3, 5], [4, 6], [0, 7], [6, 8], [7, 9], [0, 10], [1, 9], [1, 10], [0, 1]] : List (List ℕ)).getD (([1, 2, 5, 8] : List ℕ).getD k 0) [] := by decide
  have dj : ∀ k, k < 3 → ∀ m, m < 4 → ([0, 9, 10] : List ℕ).getD k 0 ≠ ([1, 2, 5, 8] : List ℕ).getD m 0 := by decide
  have sP : ∀ i : ℕ, (if (i + 1) < 0 then (i + 1) else 0 + ((i + 1) - 0) % 3) = (if (if i < 0 then i else 0 + (i - 0) % 3) + 1 < 3 then (if i < 0 then i else 0 + (i - 0) % 3) + 1 else 0) := by
    intro i
    split_ifs <;> omega
  have sQ : ∀ i : ℕ, (if (i + 1) < 0 then (i + 1) else 0 + ((i + 1) - 0) % 4) = (if (if i < 0 then i else 0 + (i - 0) % 4) + 1 < 4 then (if i < 0 then i else 0 + (i - 0) % 4) + 1 else 0) := by
    intro i
    split_ifs <;> omega
  have bP : ∀ i : ℕ, (if i < 0 then i else 0 + (i - 0) % 3) < 3 := by
    intro i
    split_ifs <;> omega
  have bQ : ∀ i : ℕ, (if i < 0 then i else 0 + (i - 0) % 4) < 4 := by
    intro i
    split_ifs <;> omega
  refine ⟨fun i => ([0, 9, 10] : List ℕ).getD (if i < 0 then i else 0 + (i - 0) % 3) 0, fun i => ([1, 2, 5, 8] : List ℕ).getD (if i < 0 then i else 0 + (i - 0) % 4) 0, by decide, by decide, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · show ([0, 9, 10] : List ℕ).getD (if (i + 1) < 0 then (i + 1) else 0 + ((i + 1) - 0) % 3) 0 ∈ ([[2, 5, 9], [2, 3], [3, 5], [4, 6], [0, 7], [6, 8], [7, 9], [0, 10], [1, 9], [1, 10], [0, 1]] : List (List ℕ)).getD (([0, 9, 10] : List ℕ).getD (if i < 0 then i else 0 + (i - 0) % 3) 0) []
      rw [sP i]
      exact aP _ (bP i)
    · show ([1, 2, 5, 8] : List ℕ).getD (if (i + 1) < 0 then (i + 1) else 0 + ((i + 1) - 0) % 4) 0 ∈ ([[2, 5, 9], [2, 3], [3, 5], [4, 6], [0, 7], [6, 8], [7, 9], [0, 10], [1, 9], [1, 10], [0, 1]] : List (List ℕ)).getD (([1, 2, 5, 8] : List ℕ).getD (if i < 0 then i else 0 + (i - 0) % 4) 0) []
      rw [sQ i]
      exact aQ _ (bQ i)
  · intro i j
    exact dj _ (bP i) _ (bQ j)

