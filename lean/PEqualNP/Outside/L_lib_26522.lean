import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26522 : (let N : List (List ℕ) := [[2, 3], [3, 4], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [1, 10], [0, 1]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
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
  have hp := key (fun v : ℕ => if v = 0 then 2 else if v = 1 then 3 else if v = 2 then 4 else if v = 3 then 5 else if v = 4 then 6 else if v = 5 then 7 else if v = 6 then 8 else if v = 7 then 9 else if v = 8 then 10 else if v = 9 then 1 else if v = 10 then 0 else 0) [0, 2, 4, 6, 8, 10] 0 (by decide) (by decide)
  have hq := key (fun v : ℕ => if v = 0 then 2 else if v = 1 then 3 else if v = 2 then 4 else if v = 3 then 5 else if v = 4 then 6 else if v = 5 then 7 else if v = 6 then 8 else if v = 7 then 9 else if v = 8 then 10 else if v = 9 then 1 else if v = 10 then 0 else 0) [1, 3, 5, 7, 9] 1 (by decide) (by decide)
  have ap : ∀ v ∈ ([0, 2, 4, 6, 8, 10] : List ℕ), (fun v : ℕ => if v = 0 then 2 else if v = 1 then 3 else if v = 2 then 4 else if v = 3 then 5 else if v = 4 then 6 else if v = 5 then 7 else if v = 6 then 8 else if v = 7 then 9 else if v = 8 then 10 else if v = 9 then 1 else if v = 10 then 0 else 0) v ∈ ([[2, 3], [3, 4], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [1, 10], [0, 1]] : List (List ℕ)).getD v [] := by decide
  have aq : ∀ v ∈ ([1, 3, 5, 7, 9] : List ℕ), (fun v : ℕ => if v = 0 then 2 else if v = 1 then 3 else if v = 2 then 4 else if v = 3 then 5 else if v = 4 then 6 else if v = 5 then 7 else if v = 6 then 8 else if v = 7 then 9 else if v = 8 then 10 else if v = 9 then 1 else if v = 10 then 0 else 0) v ∈ ([[2, 3], [3, 4], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [1, 10], [0, 1]] : List (List ℕ)).getD v [] := by decide
  have dj : ∀ v ∈ ([0, 2, 4, 6, 8, 10] : List ℕ), v ∉ ([1, 3, 5, 7, 9] : List ℕ) := by decide
  refine ⟨fun i => (fun v : ℕ => if v = 0 then 2 else if v = 1 then 3 else if v = 2 then 4 else if v = 3 then 5 else if v = 4 then 6 else if v = 5 then 7 else if v = 6 then 8 else if v = 7 then 9 else if v = 8 then 10 else if v = 9 then 1 else if v = 10 then 0 else 0)^[i] 0, fun i => (fun v : ℕ => if v = 0 then 2 else if v = 1 then 3 else if v = 2 then 4 else if v = 3 then 5 else if v = 4 then 6 else if v = 5 then 7 else if v = 6 then 8 else if v = 7 then 9 else if v = 8 then 10 else if v = 9 then 1 else if v = 10 then 0 else 0)^[i] 1, rfl, rfl, ?_, ?_⟩
  · intro i
    constructor
    · show (fun v : ℕ => if v = 0 then 2 else if v = 1 then 3 else if v = 2 then 4 else if v = 3 then 5 else if v = 4 then 6 else if v = 5 then 7 else if v = 6 then 8 else if v = 7 then 9 else if v = 8 then 10 else if v = 9 then 1 else if v = 10 then 0 else 0)^[i + 1] 0 ∈ _
      rw [Function.iterate_succ_apply']
      exact ap _ (hp i)
    · show (fun v : ℕ => if v = 0 then 2 else if v = 1 then 3 else if v = 2 then 4 else if v = 3 then 5 else if v = 4 then 6 else if v = 5 then 7 else if v = 6 then 8 else if v = 7 then 9 else if v = 8 then 10 else if v = 9 then 1 else if v = 10 then 0 else 0)^[i + 1] 1 ∈ _
      rw [Function.iterate_succ_apply']
      exact aq _ (hq i)
  · intro i j h
    have h1 := hp i
    have h2 := hq j
    have h' : (fun v : ℕ => if v = 0 then 2 else if v = 1 then 3 else if v = 2 then 4 else if v = 3 then 5 else if v = 4 then 6 else if v = 5 then 7 else if v = 6 then 8 else if v = 7 then 9 else if v = 8 then 10 else if v = 9 then 1 else if v = 10 then 0 else 0)^[i] 0 = (fun v : ℕ => if v = 0 then 2 else if v = 1 then 3 else if v = 2 then 4 else if v = 3 then 5 else if v = 4 then 6 else if v = 5 then 7 else if v = 6 then 8 else if v = 7 then 9 else if v = 8 then 10 else if v = 9 then 1 else if v = 10 then 0 else 0)^[j] 1 := h
    rw [h'] at h1
    exact dj _ h1 h2
