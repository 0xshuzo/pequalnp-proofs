import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25272 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u v, adj u v = false) →
    (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v).card = k ^ n := by
  intro n k adj h
  have hall : (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v) =
      Finset.univ := by
    apply Finset.filter_true_of_mem
    intro c _ u v huv
    rw [h u v] at huv
    exact absurd huv (by decide)
  rw [hall, Finset.card_univ]
  simp
