import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24959

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_lib_24959

theorem PEqualNP.Outside.L_lib_24959 : (
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u v, adj u v = adj v u) →
    (¬ ∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v) →
    ¬ ∃ (c : Fin n → Fin (k + 1)) (s : Fin n → Fin (k + 1)) (w : Fin (k + 1)),
      (∀ u v, adj u v = true → c u ≠ c v) ∧
      (∀ u v, adj u v = true → s u ≠ c v) ∧
      (∀ u, s u ≠ w)
  ) := by
  rintro n k adj hsym hno ⟨c, s, w, hc, hs, hsw⟩
  classical

  let c' : Fin n → Fin (k + 1) := fun u => if c u = w then s u else c u
  have hne : ∀ u, c' u ≠ w := by
    intro u
    by_cases h : c u = w
    · simp only [c', h, ↓reduceIte]; exact hsw u
    · simp only [c', h, ↓reduceIte]; exact h
  have hprop : ∀ u v, adj u v = true → c' u ≠ c' v := by
    intro u v huv
    by_cases hu : c u = w <;> by_cases hv : c v = w
    · exact absurd (hu.trans hv.symm) (hc u v huv)
    · simp only [c', hu, hv, ↓reduceIte]
      exact hs u v huv
    · simp only [c', hu, hv, ↓reduceIte]
      have h := hs v u (by rw [hsym]; exact huv)
      exact fun e => h e.symm
    · simp only [c', hu, hv, ↓reduceIte]
      exact hc u v huv

  apply hno
  refine ⟨fun u => (Fin.exists_succAbove_eq (hne u)).choose, fun u v huv h => hprop u v huv ?_⟩
  have hu := (Fin.exists_succAbove_eq (hne u)).choose_spec
  have hv := (Fin.exists_succAbove_eq (hne v)).choose_spec
  have h' : (Fin.exists_succAbove_eq (hne u)).choose = (Fin.exists_succAbove_eq (hne v)).choose := h
  rw [← hu, ← hv, h']
