import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26448 : (
  let N : List (List ℕ) := [[1, 3], [2, 8], [0, 1], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 6, 9], [0, 10], [2, 11], [0, 2]]
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 8 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N
  have stepP : ∀ j < 4, ([3, 4, 2, 0] : List ℕ).getD (if j + 1 < 4 then j + 1 else 0) 0 ∈ N.getD (([3, 4, 2, 0] : List ℕ).getD j 0) [] := by decide
  have stepQ : ∀ j < 4, ([8, 6, 7, 1] : List ℕ).getD (if j + 1 < 4 then j + 1 else 0) 0 ∈ N.getD (([8, 6, 7, 1] : List ℕ).getD j 0) [] := by decide
  have apart : ∀ j < 4, ∀ k < 4, ([3, 4, 2, 0] : List ℕ).getD j 0 ≠ ([8, 6, 7, 1] : List ℕ).getD k 0 := by decide
  have iP : ∀ i : ℕ, (if (i + 1) < 0 then (i + 1) else 0 + ((i + 1) - 0) % 4) = (if (if i < 0 then i else 0 + (i - 0) % 4) + 1 < 4 then (if i < 0 then i else 0 + (i - 0) % 4) + 1 else 0) := by intro i; split_ifs <;> omega
  have iQ : ∀ i : ℕ, (if (i + 1) < 0 then (i + 1) else 0 + ((i + 1) - 0) % 4) = (if (if i < 0 then i else 0 + (i - 0) % 4) + 1 < 4 then (if i < 0 then i else 0 + (i - 0) % 4) + 1 else 0) := by intro i; split_ifs <;> omega
  have bP : ∀ i : ℕ, (if i < 0 then i else 0 + (i - 0) % 4) < 4 := by intro i; split_ifs <;> omega
  have bQ : ∀ i : ℕ, (if i < 0 then i else 0 + (i - 0) % 4) < 4 := by intro i; split_ifs <;> omega
  refine ⟨fun i => ([3, 4, 2, 0] : List ℕ).getD (if i < 0 then i else 0 + (i - 0) % 4) 0, fun i => ([8, 6, 7, 1] : List ℕ).getD (if i < 0 then i else 0 + (i - 0) % 4) 0, by decide, by decide, ?_, ?_⟩
  · intro i
    simp only [iP i]
    exact ⟨stepP _ (bP i), stepQ _ (bQ i)⟩
  · intro i j
    exact apart _ (bP i) _ (bQ j)
