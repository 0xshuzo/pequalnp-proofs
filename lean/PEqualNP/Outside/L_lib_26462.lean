import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26462 : (
  let N : List (List ℕ) := [[1, 4, 6], [2, 4], [3, 6], [0, 7], [5, 6], [1, 3], [5, 7], [0, 5]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  refine ⟨fun i => [0, 6, 7].getD (i % 3) 0, fun i => [5, 1, 4].getD (i % 3) 0, rfl, rfl, ?_, ?_⟩
  · intro i
    have hi : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases hi with h | h | h
    · have h' : (i + 1) % 3 = 1 := by omega
      simp [h, h']
    · have h' : (i + 1) % 3 = 2 := by omega
      simp [h, h']
    · have h' : (i + 1) % 3 = 0 := by omega
      simp [h, h']
  · intro i j
    have hi : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hj : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hi with h | h | h <;> rcases hj with h' | h' | h' <;> simp [h, h']
