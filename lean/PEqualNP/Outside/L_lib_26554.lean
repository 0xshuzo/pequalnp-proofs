import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26554 : (
  let N : List (List ℕ) := [[1, 7], [2, 7], [4, 8], [1, 2, 4, 5, 6], [5, 9], [6, 10], [0, 3], [3, 8], [3, 9], [3, 10], [0, 3]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N
  have stepP : ∀ j < 5, ([0, 7, 8, 9, 10] : List ℕ).getD (if j + 1 < 5 then j + 1 else 0) 0 ∈ N.getD (([0, 7, 8, 9, 10] : List ℕ).getD j 0) [] := by decide
  have stepQ : ∀ j < 2, ([3, 6] : List ℕ).getD (if j + 1 < 2 then j + 1 else 0) 0 ∈ N.getD (([3, 6] : List ℕ).getD j 0) [] := by decide
  have apart : ∀ j < 5, ∀ k < 2, ([0, 7, 8, 9, 10] : List ℕ).getD j 0 ≠ ([3, 6] : List ℕ).getD k 0 := by decide
  have iP : ∀ i : ℕ, (if (i + 1) < 0 then (i + 1) else 0 + ((i + 1) - 0) % 5) = (if (if i < 0 then i else 0 + (i - 0) % 5) + 1 < 5 then (if i < 0 then i else 0 + (i - 0) % 5) + 1 else 0) := by intro i; split_ifs <;> omega
  have iQ : ∀ i : ℕ, (if (i + 1) < 0 then (i + 1) else 0 + ((i + 1) - 0) % 2) = (if (if i < 0 then i else 0 + (i - 0) % 2) + 1 < 2 then (if i < 0 then i else 0 + (i - 0) % 2) + 1 else 0) := by intro i; split_ifs <;> omega
  have bP : ∀ i : ℕ, (if i < 0 then i else 0 + (i - 0) % 5) < 5 := by intro i; split_ifs <;> omega
  have bQ : ∀ i : ℕ, (if i < 0 then i else 0 + (i - 0) % 2) < 2 := by intro i; split_ifs <;> omega
  refine ⟨fun i => ([0, 7, 8, 9, 10] : List ℕ).getD (if i < 0 then i else 0 + (i - 0) % 5) 0, fun i => ([3, 6] : List ℕ).getD (if i < 0 then i else 0 + (i - 0) % 2) 0, by decide, by decide, ?_, ?_⟩
  · intro i
    simp only [iP i, iQ i]
    exact ⟨stepP _ (bP i), stepQ _ (bQ i)⟩
  · intro i j
    exact apart _ (bP i) _ (bQ j)
