import Mathlib

theorem PEqualNP.Outside.L_lib_24620 :
∀ (n : ℕ) (adj adj' : Fin n → Fin n → Bool),
  (∀ u v, adj u v = true → adj' u v = true) →
  (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
  ¬ ∃ c : Fin n → Fin 3, ∀ u v, adj' u v = true → c u ≠ c v := by
  intro n adj adj' h hno hc
  obtain ⟨c, hc⟩ := hc
  exact hno ⟨c, fun u v huv => hc u v (h u v huv)⟩
