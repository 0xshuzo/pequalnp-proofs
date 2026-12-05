import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25019 : (∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → Fin k),
  (∀ u v, adj u v = true → c u ≠ c v) →
  ∃ (c' : Fin n → Fin (k + 1)) (s : Fin n → Fin (k + 1)) (w : Fin (k + 1)),
    (∀ u v, adj u v = true → c' u ≠ c' v) ∧
    (∀ u v, adj u v = true → s u ≠ c' v) ∧
    (∀ u, s u ≠ w)) := by
  intro n k adj c hc
  refine ⟨fun u => (c u).castSucc, fun u => (c u).castSucc, Fin.last k, ?_, ?_, ?_⟩
  · intro u v h e
    exact hc u v h (Fin.castSucc_injective k e)
  · intro u v h e
    exact hc u v h (Fin.castSucc_injective k e)
  · intro u
    exact Fin.castSucc_ne_last (c u)
