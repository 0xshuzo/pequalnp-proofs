import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26533 : (
  let N : List (List ℕ) := [[1, 6], [3, 6], [1, 3, 4, 5], [4, 7], [5, 8], [0, 2], [2, 7], [2, 8], [0, 2]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  refine ⟨fun i => [0, 1, 3, 4, 8].getD (i % 5) 0, fun i => [2, 5].getD (i % 2) 0, rfl, rfl, ?_, ?_⟩
  · intro i
    constructor
    · dsimp only; have h : (i + 1) % 5 = (i % 5 + 1) % 5 := by omega
      rw [h]
      have hm : ∀ a : Fin 5, [0, 1, 3, 4, 8].getD ((a.1 + 1) % 5) 0 ∈
          ([[1, 6], [3, 6], [1, 3, 4, 5], [4, 7], [5, 8], [0, 2], [2, 7], [2, 8], [0, 2]] : List (List ℕ)).getD
            ([0, 1, 3, 4, 8].getD a.1 0) [] := by decide
      exact hm ⟨i % 5, Nat.mod_lt i (by decide)⟩
    · dsimp only; have h : (i + 1) % 2 = (i % 2 + 1) % 2 := by omega
      rw [h]
      have hm : ∀ b : Fin 2, [2, 5].getD ((b.1 + 1) % 2) 0 ∈
          ([[1, 6], [3, 6], [1, 3, 4, 5], [4, 7], [5, 8], [0, 2], [2, 7], [2, 8], [0, 2]] : List (List ℕ)).getD
            ([2, 5].getD b.1 0) [] := by decide
      exact hm ⟨i % 2, Nat.mod_lt i (by decide)⟩
  · intro i j
    have hm : ∀ (a : Fin 5) (b : Fin 2), [0, 1, 3, 4, 8].getD a.1 0 ≠ [2, 5].getD b.1 0 := by decide
    exact hm ⟨i % 5, Nat.mod_lt i (by decide)⟩ ⟨j % 2, Nat.mod_lt j (by decide)⟩
