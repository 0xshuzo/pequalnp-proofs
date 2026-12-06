import Mathlib.Data.Nat.Notation

theorem PEqualNP.Outside.L_lib_26549 : (
  let N : List (List ℕ) := [[2, 7], [0, 7, 8], [4, 8], [0, 4], [5, 9], [6, 10], [1, 11], [3, 8], [3, 9], [3, 10], [3, 11], [1, 3]]
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  let p : ℕ → ℕ := fun i => [1, 8, 9, 10, 11].getD (i % 5) 0
  let q : ℕ → ℕ := fun i => [3, 0, 7].getD (i % 3) 0
  have hpi : ∀ i, ∃ r : Fin 5, p i = [1, 8, 9, 10, 11].getD r.1 0 := fun i => by
    exact ⟨⟨i % 5, Nat.mod_lt i (by decide)⟩, rfl⟩
  have hqi : ∀ j, ∃ r : Fin 3, q j = [3, 0, 7].getD r.1 0 := fun j => by
    exact ⟨⟨j % 3, Nat.mod_lt j (by decide)⟩, rfl⟩
  refine ⟨p, q, by decide, by decide, ?_, ?_⟩
  · intro i; constructor
    · have hm : ∀ r : Fin 5, [1, 8, 9, 10, 11].getD (if r.1 + 1 < 5 then r.1 + 1 else 0) 0 ∈ ([[2, 7], [0, 7, 8], [4, 8], [0, 4], [5, 9], [6, 10], [1, 11], [3, 8], [3, 9], [3, 10], [3, 11], [1, 3]] : List (List ℕ)).getD ([1, 8, 9, 10, 11].getD r.1 0) [] := by decide
      have hr : (i + 1) % 5 = if i % 5 + 1 < 5 then i % 5 + 1 else 0 := by split <;> omega
      simpa [p, q, hr] using hm ⟨i % 5, Nat.mod_lt i (by decide)⟩
    · have hm : ∀ r : Fin 3, [3, 0, 7].getD (if r.1 + 1 < 3 then r.1 + 1 else 0) 0 ∈ ([[2, 7], [0, 7, 8], [4, 8], [0, 4], [5, 9], [6, 10], [1, 11], [3, 8], [3, 9], [3, 10], [3, 11], [1, 3]] : List (List ℕ)).getD ([3, 0, 7].getD r.1 0) [] := by decide
      have hr : (i + 1) % 3 = if i % 3 + 1 < 3 then i % 3 + 1 else 0 := by split <;> omega
      simpa [p, q, hr] using hm ⟨i % 3, Nat.mod_lt i (by decide)⟩
  · intro i j
    obtain ⟨r1, hr1⟩ := hpi i
    obtain ⟨r2, hr2⟩ := hqi j
    rw [hr1, hr2]
    have hd : ∀ (r1 : Fin 5) (r2 : Fin 3), [1, 8, 9, 10, 11].getD r1.1 0 ≠ [3, 0, 7].getD r2.1 0 := by decide
    exact hd r1 r2
