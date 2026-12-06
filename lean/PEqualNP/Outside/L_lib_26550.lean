import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26550 : (let N : List (List ℕ) := [[1, 6], [3, 6, 7], [1, 3, 4, 5, 10], [4, 7, 8], [5, 8, 9, 10], [0, 9], [2, 7], [2, 8], [2, 9], [0, 2], [0, 9]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  have key : ∀ (nxt : ℕ → ℕ) (S : List ℕ) (a : ℕ), a ∈ S → (∀ v ∈ S, nxt v ∈ S) → ∀ i : ℕ, nxt^[i] a ∈ S := by
    intro nxt S a ha hS i
    induction i with
    | zero => simpa using ha
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hS _ ih
  have hp := key (fun v : ℕ => if v = 0 then 1 else if v = 1 then 3 else if v = 2 then 10 else if v = 3 then 4 else if v = 4 then 5 else if v = 5 then 0 else if v = 9 then 2 else if v = 10 then 9 else 0) [0, 1, 3, 4, 5] 0 (by decide) (by decide)
  have hq := key (fun v : ℕ => if v = 0 then 1 else if v = 1 then 3 else if v = 2 then 10 else if v = 3 then 4 else if v = 4 then 5 else if v = 5 then 0 else if v = 9 then 2 else if v = 10 then 9 else 0) [2, 10, 9] 2 (by decide) (by decide)
  have ap : ∀ v ∈ ([0, 1, 3, 4, 5] : List ℕ), (fun v : ℕ => if v = 0 then 1 else if v = 1 then 3 else if v = 2 then 10 else if v = 3 then 4 else if v = 4 then 5 else if v = 5 then 0 else if v = 9 then 2 else if v = 10 then 9 else 0) v ∈ ([[1, 6], [3, 6, 7], [1, 3, 4, 5, 10], [4, 7, 8], [5, 8, 9, 10], [0, 9], [2, 7], [2, 8], [2, 9], [0, 2], [0, 9]] : List (List ℕ)).getD v [] := by decide
  have aq : ∀ v ∈ ([2, 10, 9] : List ℕ), (fun v : ℕ => if v = 0 then 1 else if v = 1 then 3 else if v = 2 then 10 else if v = 3 then 4 else if v = 4 then 5 else if v = 5 then 0 else if v = 9 then 2 else if v = 10 then 9 else 0) v ∈ ([[1, 6], [3, 6, 7], [1, 3, 4, 5, 10], [4, 7, 8], [5, 8, 9, 10], [0, 9], [2, 7], [2, 8], [2, 9], [0, 2], [0, 9]] : List (List ℕ)).getD v [] := by decide
  have dj : ∀ v ∈ ([0, 1, 3, 4, 5] : List ℕ), v ∉ ([2, 10, 9] : List ℕ) := by decide
  refine ⟨fun i => (fun v : ℕ => if v = 0 then 1 else if v = 1 then 3 else if v = 2 then 10 else if v = 3 then 4 else if v = 4 then 5 else if v = 5 then 0 else if v = 9 then 2 else if v = 10 then 9 else 0)^[i] 0, fun i => (fun v : ℕ => if v = 0 then 1 else if v = 1 then 3 else if v = 2 then 10 else if v = 3 then 4 else if v = 4 then 5 else if v = 5 then 0 else if v = 9 then 2 else if v = 10 then 9 else 0)^[i] 2, rfl, rfl, ?_, ?_⟩
  · intro i
    constructor
    · show (fun v : ℕ => if v = 0 then 1 else if v = 1 then 3 else if v = 2 then 10 else if v = 3 then 4 else if v = 4 then 5 else if v = 5 then 0 else if v = 9 then 2 else if v = 10 then 9 else 0)^[i + 1] 0 ∈ _
      rw [Function.iterate_succ_apply']
      exact ap _ (hp i)
    · show (fun v : ℕ => if v = 0 then 1 else if v = 1 then 3 else if v = 2 then 10 else if v = 3 then 4 else if v = 4 then 5 else if v = 5 then 0 else if v = 9 then 2 else if v = 10 then 9 else 0)^[i + 1] 2 ∈ _
      rw [Function.iterate_succ_apply']
      exact aq _ (hq i)
  · intro i j h
    have h1 := hp i
    have h2 := hq j
    have h' : (fun v : ℕ => if v = 0 then 1 else if v = 1 then 3 else if v = 2 then 10 else if v = 3 then 4 else if v = 4 then 5 else if v = 5 then 0 else if v = 9 then 2 else if v = 10 then 9 else 0)^[i] 0 = (fun v : ℕ => if v = 0 then 1 else if v = 1 then 3 else if v = 2 then 10 else if v = 3 then 4 else if v = 4 then 5 else if v = 5 then 0 else if v = 9 then 2 else if v = 10 then 9 else 0)^[j] 2 := h
    rw [h'] at h1
    exact dj _ h1 h2
