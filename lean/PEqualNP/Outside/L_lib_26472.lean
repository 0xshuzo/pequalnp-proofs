import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26472 : (let N : List (List ℕ) := [[1, 4], [2, 5, 9], [5, 7], [0, 9], [0, 6], [3, 4], [1, 7], [0, 8], [5, 9], [0, 4]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  refine ⟨fun i => Nat.rec 0 (fun _ v => ([1, 9, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0) i,
    fun i => Nat.rec 5 (fun _ v => ([0, 0, 0, 0, 6, 4, 7, 8, 5, 0] : List ℕ).getD v 0) i, rfl, rfl, ?_, ?_⟩
  · have hS : ∀ v ∈ ([0, 1, 9] : List ℕ), ([1, 9, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0 ∈ ([0, 1, 9] : List ℕ) := by decide
    have hT : ∀ v ∈ ([5, 4, 6, 7, 8] : List ℕ), ([0, 0, 0, 0, 6, 4, 7, 8, 5, 0] : List ℕ).getD v 0 ∈ ([5, 4, 6, 7, 8] : List ℕ) := by decide
    have hNS : ∀ v ∈ ([0, 1, 9] : List ℕ), ([1, 9, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0 ∈ ([[1, 4], [2, 5, 9], [5, 7], [0, 9], [0, 6], [3, 4], [1, 7], [0, 8], [5, 9], [0, 4]] : List (List ℕ)).getD v [] := by decide
    have hNT : ∀ v ∈ ([5, 4, 6, 7, 8] : List ℕ), ([0, 0, 0, 0, 6, 4, 7, 8, 5, 0] : List ℕ).getD v 0 ∈ ([[1, 4], [2, 5, 9], [5, 7], [0, 9], [0, 6], [3, 4], [1, 7], [0, 8], [5, 9], [0, 4]] : List (List ℕ)).getD v [] := by decide
    have hp : ∀ i, (Nat.rec 0 (fun _ v => ([1, 9, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0) i : ℕ) ∈ ([0, 1, 9] : List ℕ) := by
      intro i; induction i with
      | zero => decide
      | succ k ih => exact hS _ ih
    have hq : ∀ i, (Nat.rec 5 (fun _ v => ([0, 0, 0, 0, 6, 4, 7, 8, 5, 0] : List ℕ).getD v 0) i : ℕ) ∈ ([5, 4, 6, 7, 8] : List ℕ) := by
      intro i; induction i with
      | zero => decide
      | succ k ih => exact hT _ ih
    intro i
    exact ⟨hNS _ (hp i), hNT _ (hq i)⟩
  · have hp : ∀ i, (Nat.rec 0 (fun _ v => ([1, 9, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0) i : ℕ) ∈ ([0, 1, 9] : List ℕ) := by
      have hS : ∀ v ∈ ([0, 1, 9] : List ℕ), ([1, 9, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD v 0 ∈ ([0, 1, 9] : List ℕ) := by decide
      intro i; induction i with
      | zero => decide
      | succ k ih => exact hS _ ih
    have hq : ∀ i, (Nat.rec 5 (fun _ v => ([0, 0, 0, 0, 6, 4, 7, 8, 5, 0] : List ℕ).getD v 0) i : ℕ) ∈ ([5, 4, 6, 7, 8] : List ℕ) := by
      have hT : ∀ v ∈ ([5, 4, 6, 7, 8] : List ℕ), ([0, 0, 0, 0, 6, 4, 7, 8, 5, 0] : List ℕ).getD v 0 ∈ ([5, 4, 6, 7, 8] : List ℕ) := by decide
      intro i; induction i with
      | zero => decide
      | succ k ih => exact hT _ ih
    have hD : ∀ v ∈ ([0, 1, 9] : List ℕ), v ∉ ([5, 4, 6, 7, 8] : List ℕ) := by decide
    intro i j h
    exact hD _ (hp i) ((congrArg (fun x => x ∈ ([5, 4, 6, 7, 8] : List ℕ)) h).mpr (hq j))
