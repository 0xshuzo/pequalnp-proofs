import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25334_aux

theorem main :
  ∀ (n k : ℕ) (D : Fin n → Fin n → Bool) (p : Fin n → Fin n) (a b : Fin n),
    (¬ ∃ col : Fin n → Fin k, ∀ u v, (if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D u v) = true → col (p u) ≠ col (p v)) →
    (¬ ∃ col : Fin n → Fin k, ∀ u v, D u v = true →
        col (if p u = p b then p a else p u) ≠ col (if p v = p b then p a else p v)) →
    ¬ ∃ col : Fin n → Fin k, ∀ u v, D u v = true → col (p u) ≠ col (p v) := by
  intro n k D p a b h1 h2 hc
  obtain ⟨col, hcol⟩ := hc
  by_cases hab : col (p a) = col (p b)
  · apply h2
    refine ⟨col, fun u v huv => ?_⟩
    have e : ∀ w, col (if p w = p b then p a else p w) = col (p w) := by
      intro w
      split_ifs with h
      · rw [hab, h]
      · rfl
    rw [e u, e v]
    exact hcol u v huv
  · apply h1
    refine ⟨col, fun u v huv => ?_⟩
    split_ifs at huv with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact fun e => hab e.symm
    · exact hcol u v huv

end PEqualNP.Outside.L_lib_25334_aux

theorem PEqualNP.Outside.L_lib_25334 :
  ∀ (n k : ℕ) (D : Fin n → Fin n → Bool) (p : Fin n → Fin n) (a b : Fin n),
    (¬ ∃ col : Fin n → Fin k, ∀ u v, (if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D u v) = true → col (p u) ≠ col (p v)) →
    (¬ ∃ col : Fin n → Fin k, ∀ u v, D u v = true →
        col (if p u = p b then p a else p u) ≠ col (if p v = p b then p a else p v)) →
    ¬ ∃ col : Fin n → Fin k, ∀ u v, D u v = true → col (p u) ≠ col (p v) := by
  exact PEqualNP.Outside.L_lib_25334_aux.main
