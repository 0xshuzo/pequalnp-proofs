import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26543 : (
  let N : List (List ℕ) := [[1, 6], [2, 6], [3, 8], [4, 6], [5, 10], [0, 6], [0, 7], [1, 8], [0, 9], [3, 10], [0, 11], [5, 6]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  have hA : ∀ v ∈ ([0, 1, 2, 3, 4, 5] : List ℕ), (fun v : ℕ => ([1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6] : List ℕ).getD v 0) v ∈ ([0, 1, 2, 3, 4, 5] : List ℕ) ∧ (fun v : ℕ => ([1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6] : List ℕ).getD v 0) v ∈ ([[1, 6], [2, 6], [3, 8], [4, 6], [5, 10], [0, 6], [0, 7], [1, 8], [0, 9], [3, 10], [0, 11], [5, 6]] : List (List ℕ)).getD v [] := by decide
  have hB : ∀ v ∈ ([6, 7, 8, 9, 10, 11] : List ℕ), (fun v : ℕ => ([1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6] : List ℕ).getD v 0) v ∈ ([6, 7, 8, 9, 10, 11] : List ℕ) ∧ (fun v : ℕ => ([1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6] : List ℕ).getD v 0) v ∈ ([[1, 6], [2, 6], [3, 8], [4, 6], [5, 10], [0, 6], [0, 7], [1, 8], [0, 9], [3, 10], [0, 11], [5, 6]] : List (List ℕ)).getD v [] := by decide
  have hAB : ∀ x ∈ ([0, 1, 2, 3, 4, 5] : List ℕ), ∀ y ∈ ([6, 7, 8, 9, 10, 11] : List ℕ), x ≠ y := by decide
  have invA : ∀ i : ℕ, (fun v : ℕ => ([1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6] : List ℕ).getD v 0)^[i] 0 ∈ ([0, 1, 2, 3, 4, 5] : List ℕ) := by
    intro i
    induction i with
    | zero => decide
    | succ k ih => rw [Function.iterate_succ_apply']; exact (hA _ ih).1
  have invB : ∀ i : ℕ, (fun v : ℕ => ([1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6] : List ℕ).getD v 0)^[i] 7 ∈ ([6, 7, 8, 9, 10, 11] : List ℕ) := by
    intro i
    induction i with
    | zero => decide
    | succ k ih => rw [Function.iterate_succ_apply']; exact (hB _ ih).1
  refine ⟨fun i => (fun v : ℕ => ([1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6] : List ℕ).getD v 0)^[i] 0, fun i => (fun v : ℕ => ([1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6] : List ℕ).getD v 0)^[i] 7, rfl, rfl, fun i => ⟨?_, ?_⟩, fun i j => hAB _ (invA i) _ (invB j)⟩
  · show (fun v : ℕ => ([1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6] : List ℕ).getD v 0)^[i + 1] 0 ∈ ([[1, 6], [2, 6], [3, 8], [4, 6], [5, 10], [0, 6], [0, 7], [1, 8], [0, 9], [3, 10], [0, 11], [5, 6]] : List (List ℕ)).getD ((fun v : ℕ => ([1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6] : List ℕ).getD v 0)^[i] 0) []
    rw [Function.iterate_succ_apply']
    exact (hA _ (invA i)).2
  · show (fun v : ℕ => ([1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6] : List ℕ).getD v 0)^[i + 1] 7 ∈ ([[1, 6], [2, 6], [3, 8], [4, 6], [5, 10], [0, 6], [0, 7], [1, 8], [0, 9], [3, 10], [0, 11], [5, 6]] : List (List ℕ)).getD ((fun v : ℕ => ([1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6] : List ℕ).getD v 0)^[i] 7) []
    rw [Function.iterate_succ_apply']
    exact (hB _ (invB i)).2
