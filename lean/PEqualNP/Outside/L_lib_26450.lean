import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26450 : (
  let N : List (List ℕ) := [[2, 4, 6], [0, 6], [3, 8], [1, 4], [5, 10], [1, 6], [1, 7], [0, 8], [1, 9], [3, 10], [1, 11], [5, 6]]
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  have aP : ∀ k, k < 4 → ([1, 0, 4, 5] : List ℕ).getD (if k + 1 < 4 then k + 1 else 0) 0 ∈ ([[2, 4, 6], [0, 6], [3, 8], [1, 4], [5, 10], [1, 6], [1, 7], [0, 8], [1, 9], [3, 10], [1, 11], [5, 6]] : List (List ℕ)).getD (([1, 0, 4, 5] : List ℕ).getD k 0) [] := by decide
  have aQ : ∀ k, k < 7 → ([2, 8, 9, 10, 11, 6, 7] : List ℕ).getD (if k + 1 < 7 then k + 1 else 1) 0 ∈ ([[2, 4, 6], [0, 6], [3, 8], [1, 4], [5, 10], [1, 6], [1, 7], [0, 8], [1, 9], [3, 10], [1, 11], [5, 6]] : List (List ℕ)).getD (([2, 8, 9, 10, 11, 6, 7] : List ℕ).getD k 0) [] := by decide
  have dj : ∀ k, k < 4 → ∀ m, m < 7 → ([1, 0, 4, 5] : List ℕ).getD k 0 ≠ ([2, 8, 9, 10, 11, 6, 7] : List ℕ).getD m 0 := by decide
  have sP : ∀ i : ℕ, (if (i + 1) < 0 then (i + 1) else 0 + ((i + 1) - 0) % 4) = (if (if i < 0 then i else 0 + (i - 0) % 4) + 1 < 4 then (if i < 0 then i else 0 + (i - 0) % 4) + 1 else 0) := by
    intro i
    split_ifs <;> omega
  have sQ : ∀ i : ℕ, (if (i + 1) < 1 then (i + 1) else 1 + ((i + 1) - 1) % 6) = (if (if i < 1 then i else 1 + (i - 1) % 6) + 1 < 7 then (if i < 1 then i else 1 + (i - 1) % 6) + 1 else 1) := by
    intro i
    split_ifs <;> omega
  have bP : ∀ i : ℕ, (if i < 0 then i else 0 + (i - 0) % 4) < 4 := by
    intro i
    split_ifs <;> omega
  have bQ : ∀ i : ℕ, (if i < 1 then i else 1 + (i - 1) % 6) < 7 := by
    intro i
    split_ifs <;> omega
  refine ⟨fun i => ([1, 0, 4, 5] : List ℕ).getD (if i < 0 then i else 0 + (i - 0) % 4) 0, fun i => ([2, 8, 9, 10, 11, 6, 7] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 6) 0, by decide, by decide, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · show ([1, 0, 4, 5] : List ℕ).getD (if (i + 1) < 0 then (i + 1) else 0 + ((i + 1) - 0) % 4) 0 ∈ ([[2, 4, 6], [0, 6], [3, 8], [1, 4], [5, 10], [1, 6], [1, 7], [0, 8], [1, 9], [3, 10], [1, 11], [5, 6]] : List (List ℕ)).getD (([1, 0, 4, 5] : List ℕ).getD (if i < 0 then i else 0 + (i - 0) % 4) 0) []
      rw [sP i]
      exact aP _ (bP i)
    · show ([2, 8, 9, 10, 11, 6, 7] : List ℕ).getD (if (i + 1) < 1 then (i + 1) else 1 + ((i + 1) - 1) % 6) 0 ∈ ([[2, 4, 6], [0, 6], [3, 8], [1, 4], [5, 10], [1, 6], [1, 7], [0, 8], [1, 9], [3, 10], [1, 11], [5, 6]] : List (List ℕ)).getD (([2, 8, 9, 10, 11, 6, 7] : List ℕ).getD (if i < 1 then i else 1 + (i - 1) % 6) 0) []
      rw [sQ i]
      exact aQ _ (bQ i)
  · intro i j
    exact dj _ (bP i) _ (bQ j)

