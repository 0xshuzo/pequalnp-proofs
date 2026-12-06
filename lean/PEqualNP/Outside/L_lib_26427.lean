import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26427 : (
  let N : List (List ℕ) := [[2, 4, 5], [2, 7], [3, 4], [0, 5], [1, 5], [0, 8], [1, 2], [0, 3], [1, 6]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  refine ⟨fun i => if i % 2 = 0 then 0 else 5,
    fun i => if i % 3 = 0 then 1 else if i % 3 = 1 then 2 else 4,
    rfl, rfl, ?_, ?_⟩
  · intro i
    constructor
    · rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with h | h
      · have h' : (i + 1) % 2 = 1 := by omega
        dsimp only
        rw [h, h']
        decide
      · have h' : (i + 1) % 2 = 0 := by omega
        dsimp only
        rw [h, h']
        decide
    · rcases (show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega) with h | h | h
      · have h' : (i + 1) % 3 = 1 := by omega
        dsimp only
        rw [h, h']
        decide
      · have h' : (i + 1) % 3 = 2 := by omega
        dsimp only
        rw [h, h']
        decide
      · have h' : (i + 1) % 3 = 0 := by omega
        dsimp only
        rw [h, h']
        decide
  · intro i j
    rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with hi | hi <;>
      rcases (show j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 by omega) with hj | hj | hj <;>
      (dsimp only; rw [hi, hj]; decide)
