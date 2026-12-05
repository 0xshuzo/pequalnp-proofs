import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24755 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)),
    (∀ u v, u ∈ S → v ∉ S → adj u v = false ∧ adj v u = false) →
    ((∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v) ↔
     ((∃ c : Fin n → Fin k, ∀ u v, u ∈ S → v ∈ S → adj u v = true → c u ≠ c v) ∧
      (∃ c : Fin n → Fin k, ∀ u v, u ∉ S → v ∉ S → adj u v = true → c u ≠ c v))) := by
  intro n k adj S hS
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨⟨c, fun u v _ _ h => hc u v h⟩, ⟨c, fun u v _ _ h => hc u v h⟩⟩
  · rintro ⟨⟨c1, h1⟩, ⟨c2, h2⟩⟩
    refine ⟨fun u => if u ∈ S then c1 u else c2 u, ?_⟩
    intro u v huv
    show (if u ∈ S then c1 u else c2 u) ≠ (if v ∈ S then c1 v else c2 v)
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · rw [if_pos hu, if_pos hv]
      exact h1 u v hu hv huv
    · rw [(hS u v hu hv).1] at huv
      exact absurd huv (by decide)
    · rw [(hS v u hv hu).2] at huv
      exact absurd huv (by decide)
    · rw [if_neg hu, if_neg hv]
      exact h2 u v hu hv huv
