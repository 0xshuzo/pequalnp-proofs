import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26516 : (
  let N : List (List ℕ) := [[2, 3], [3, 4], [3, 4], [1, 4], [0, 1]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  have hA : ∀ v ∈ ([0, 2, 4] : List ℕ), (fun v : ℕ => ([2, 3, 4, 1, 0] : List ℕ).getD v 0) v ∈ ([0, 2, 4] : List ℕ) ∧ (fun v : ℕ => ([2, 3, 4, 1, 0] : List ℕ).getD v 0) v ∈ ([[2, 3], [3, 4], [3, 4], [1, 4], [0, 1]] : List (List ℕ)).getD v [] := by decide
  have hB : ∀ v ∈ ([1, 3] : List ℕ), (fun v : ℕ => ([2, 3, 4, 1, 0] : List ℕ).getD v 0) v ∈ ([1, 3] : List ℕ) ∧ (fun v : ℕ => ([2, 3, 4, 1, 0] : List ℕ).getD v 0) v ∈ ([[2, 3], [3, 4], [3, 4], [1, 4], [0, 1]] : List (List ℕ)).getD v [] := by decide
  have hAB : ∀ x ∈ ([0, 2, 4] : List ℕ), ∀ y ∈ ([1, 3] : List ℕ), x ≠ y := by decide
  have invA : ∀ i : ℕ, (fun v : ℕ => ([2, 3, 4, 1, 0] : List ℕ).getD v 0)^[i] 0 ∈ ([0, 2, 4] : List ℕ) := by
    intro i
    induction i with
    | zero => decide
    | succ k ih => rw [Function.iterate_succ_apply']; exact (hA _ ih).1
  have invB : ∀ i : ℕ, (fun v : ℕ => ([2, 3, 4, 1, 0] : List ℕ).getD v 0)^[i] 1 ∈ ([1, 3] : List ℕ) := by
    intro i
    induction i with
    | zero => decide
    | succ k ih => rw [Function.iterate_succ_apply']; exact (hB _ ih).1
  refine ⟨fun i => (fun v : ℕ => ([2, 3, 4, 1, 0] : List ℕ).getD v 0)^[i] 0, fun i => (fun v : ℕ => ([2, 3, 4, 1, 0] : List ℕ).getD v 0)^[i] 1, rfl, rfl, fun i => ⟨?_, ?_⟩, fun i j => hAB _ (invA i) _ (invB j)⟩
  · show (fun v : ℕ => ([2, 3, 4, 1, 0] : List ℕ).getD v 0)^[i + 1] 0 ∈ ([[2, 3], [3, 4], [3, 4], [1, 4], [0, 1]] : List (List ℕ)).getD ((fun v : ℕ => ([2, 3, 4, 1, 0] : List ℕ).getD v 0)^[i] 0) []
    rw [Function.iterate_succ_apply']
    exact (hA _ (invA i)).2
  · show (fun v : ℕ => ([2, 3, 4, 1, 0] : List ℕ).getD v 0)^[i + 1] 1 ∈ ([[2, 3], [3, 4], [3, 4], [1, 4], [0, 1]] : List (List ℕ)).getD ((fun v : ℕ => ([2, 3, 4, 1, 0] : List ℕ).getD v 0)^[i] 1) []
    rw [Function.iterate_succ_apply']
    exact (hB _ (invB i)).2
