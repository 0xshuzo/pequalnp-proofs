import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25161 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (c s : Fin n → Fin (k + 1)) (w : Fin (k + 1)),
    (∀ u v, adj u v = adj v u) →
    (∀ u v, adj u v = true → c u ≠ c v) →
    (∀ u v, adj u v = true → s u ≠ c v) →
    (∀ u, s u ≠ w) →
    (∀ u v, adj u v = true → (if c u = w then s u else c u) ≠ (if c v = w then s v else c v)) ∧
    (∀ u, (if c u = w then s u else c u) ≠ w) := by
  intro n k adj c s w hsym hc hs hw
  constructor
  · intro u v huv
    by_cases hu : c u = w <;> by_cases hv : c v = w
    · exact absurd (hu.trans hv.symm) (hc u v huv)
    · rw [if_pos hu, if_neg hv]
      exact hs u v huv
    · rw [if_neg hu, if_pos hv]
      exact fun h => hs v u (by rw [hsym]; exact huv) h.symm
    · rw [if_neg hu, if_neg hv]
      exact hc u v huv
  · intro u
    by_cases hu : c u = w
    · rw [if_pos hu]
      exact hw u
    · rw [if_neg hu]
      exact hu
