import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26454 : (
  let N : List (List ℕ) := [[1, 3], [3, 4, 5], [1, 4], [1, 2, 4, 5], [0, 5], [0, 1, 3]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N

  refine ⟨fun i => if i % 3 = 0 then 0 else if i % 3 = 1 then 3 else 4,
    fun i => if i = 0 then 2 else if i % 2 = 1 then 1 else 5, by simp, by simp, ?_, ?_⟩
  · intro i
    constructor
    · rcases (by omega : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2) with h | h | h
      · have e : (i + 1) % 3 = 1 := by omega
        simp only [e, h]; decide
      · have e : (i + 1) % 3 = 2 := by omega
        simp only [e, h]; decide
      · have e : (i + 1) % 3 = 0 := by omega
        simp only [e, h]; decide
    · rcases (by omega : i = 0 ∨ (i ≠ 0 ∧ i % 2 = 1) ∨ (i ≠ 0 ∧ i % 2 = 0)) with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h; decide
      · have e1 : i + 1 ≠ 0 := by omega
        have e2 : (i + 1) % 2 = 0 := by omega
        simp only [e1, e2, h1, h2]; decide
      · have e1 : i + 1 ≠ 0 := by omega
        have e2 : (i + 1) % 2 = 1 := by omega
        simp only [e1, e2, h1, h2]; decide
  · intro i j
    dsimp only
    split_ifs <;> decide
