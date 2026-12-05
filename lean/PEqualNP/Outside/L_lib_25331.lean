import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25331 :
  ∀ (k m : ℕ) (c s : ℕ → Fin k) (w : Fin k),
    c 0 ≠ w →
    (((c 0 = c m ∨ c 0 = s m) ∧ (c m = w ∨ c 0 = c m)) ↔
      (if c m = w then s m else c m) = c 0) := by
  intro k m c s w h0
  by_cases h : c m = w
  · rw [if_pos h]
    constructor
    · rintro ⟨h1 | h1, _⟩
      · exact absurd (h1.trans h) h0
      · exact h1.symm
    · intro h1
      exact ⟨Or.inr h1.symm, Or.inl h⟩
  · rw [if_neg h]
    constructor
    · rintro ⟨_, h2 | h2⟩
      · exact absurd h2 h
      · exact h2.symm
    · intro h1
      exact ⟨Or.inl h1.symm, Or.inr h1.symm⟩
