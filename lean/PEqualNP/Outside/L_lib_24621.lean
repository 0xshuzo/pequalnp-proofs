import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24621 :
  ∀ (n m : ℕ) (adj : Fin n → Fin n → Bool) (adj' : Fin m → Fin m → Bool) (f : Fin n → Fin m),
    (∀ u v, adj u v = true → adj' (f u) (f v) = true) →
    (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
    ¬ ∃ c : Fin m → Fin 3, ∀ a b, adj' a b = true → c a ≠ c b := by
  intro n m adj adj' f hf hG hH
  obtain ⟨c, hc⟩ := hH
  exact hG ⟨fun u => c (f u), fun u v huv => hc _ _ (hf u v huv)⟩
