import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25327 :
  ∀ (n : ℕ) (p : Fin n → Fin n) (a b u v : Fin n),
    ((if p u = p b then p a else p u) = (if p v = p b then p a else p v)) ↔
      (p u = p v ∨ ((p u = p a ∨ p u = p b) ∧ (p v = p a ∨ p v = p b))) := by
  intro n p a b u v
  generalize p u = X
  generalize p v = Y
  generalize p a = A
  generalize p b = B
  by_cases hX : X = B <;> by_cases hY : Y = B
  · rw [if_pos hX, if_pos hY]
    subst hX
    subst hY
    simp
  · rw [if_pos hX, if_neg hY]
    subst hX
    constructor
    · intro h
      right
      exact ⟨Or.inr rfl, Or.inl h.symm⟩
    · rintro (h | ⟨_, h | h⟩)
      · exact absurd h.symm hY
      · exact h.symm
      · exact absurd h hY
  · rw [if_neg hX, if_pos hY]
    subst hY
    constructor
    · intro h
      right
      exact ⟨Or.inl h, Or.inr rfl⟩
    · rintro (h | ⟨h | h, _⟩)
      · exact absurd h hX
      · exact h
      · exact absurd h hX
  · rw [if_neg hX, if_neg hY]
    constructor
    · exact Or.inl
    · rintro (h | ⟨h1 | h1, h2 | h2⟩)
      · exact h
      · exact h1.trans h2.symm
      · exact absurd h2 hY
      · exact absurd h1 hX
      · exact absurd h1 hX
