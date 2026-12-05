import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25325 :
    (∀ (n k : ℕ) (D : Fin n → Fin n → Bool) (p : Fin n → Fin n) (a b : Fin n) (col : Fin n → Fin k),
  (∀ u v, D u v = true → col (p u) ≠ col (p v)) → col (p a) ≠ col (p b) →
  ∀ u v, (if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D u v) = true → col (p u) ≠ col (p v)) := by
  intro n k D p a b col hD hab u v h
  split_ifs at h with hc
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact fun e => hab e.symm
  · exact hD u v h
