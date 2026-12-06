import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26484 : (
  let N : List (List ℕ) := [[1, 4, 5], [2, 4], [0, 4], [1, 2, 4], [0, 2, 5], [1, 2, 3]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  have hA : ∀ v ∈ ([0, 1, 2] : List ℕ), (fun v : ℕ => ([1, 2, 0, 4, 5, 3] : List ℕ).getD v 0) v ∈ ([0, 1, 2] : List ℕ) ∧ (fun v : ℕ => ([1, 2, 0, 4, 5, 3] : List ℕ).getD v 0) v ∈ ([[1, 4, 5], [2, 4], [0, 4], [1, 2, 4], [0, 2, 5], [1, 2, 3]] : List (List ℕ)).getD v [] := by decide
  have hB : ∀ v ∈ ([3, 4, 5] : List ℕ), (fun v : ℕ => ([1, 2, 0, 4, 5, 3] : List ℕ).getD v 0) v ∈ ([3, 4, 5] : List ℕ) ∧ (fun v : ℕ => ([1, 2, 0, 4, 5, 3] : List ℕ).getD v 0) v ∈ ([[1, 4, 5], [2, 4], [0, 4], [1, 2, 4], [0, 2, 5], [1, 2, 3]] : List (List ℕ)).getD v [] := by decide
  have hAB : ∀ x ∈ ([0, 1, 2] : List ℕ), ∀ y ∈ ([3, 4, 5] : List ℕ), x ≠ y := by decide
  have invA : ∀ i : ℕ, (fun v : ℕ => ([1, 2, 0, 4, 5, 3] : List ℕ).getD v 0)^[i] 0 ∈ ([0, 1, 2] : List ℕ) := by
    intro i
    induction i with
    | zero => decide
    | succ k ih => rw [Function.iterate_succ_apply']; exact (hA _ ih).1
  have invB : ∀ i : ℕ, (fun v : ℕ => ([1, 2, 0, 4, 5, 3] : List ℕ).getD v 0)^[i] 3 ∈ ([3, 4, 5] : List ℕ) := by
    intro i
    induction i with
    | zero => decide
    | succ k ih => rw [Function.iterate_succ_apply']; exact (hB _ ih).1
  refine ⟨fun i => (fun v : ℕ => ([1, 2, 0, 4, 5, 3] : List ℕ).getD v 0)^[i] 0, fun i => (fun v : ℕ => ([1, 2, 0, 4, 5, 3] : List ℕ).getD v 0)^[i] 3, rfl, rfl, fun i => ⟨?_, ?_⟩, fun i j => hAB _ (invA i) _ (invB j)⟩
  · show (fun v : ℕ => ([1, 2, 0, 4, 5, 3] : List ℕ).getD v 0)^[i + 1] 0 ∈ ([[1, 4, 5], [2, 4], [0, 4], [1, 2, 4], [0, 2, 5], [1, 2, 3]] : List (List ℕ)).getD ((fun v : ℕ => ([1, 2, 0, 4, 5, 3] : List ℕ).getD v 0)^[i] 0) []
    rw [Function.iterate_succ_apply']
    exact (hA _ (invA i)).2
  · show (fun v : ℕ => ([1, 2, 0, 4, 5, 3] : List ℕ).getD v 0)^[i + 1] 3 ∈ ([[1, 4, 5], [2, 4], [0, 4], [1, 2, 4], [0, 2, 5], [1, 2, 3]] : List (List ℕ)).getD ((fun v : ℕ => ([1, 2, 0, 4, 5, 3] : List ℕ).getD v 0)^[i] 3) []
    rw [Function.iterate_succ_apply']
    exact (hB _ (invB i)).2
