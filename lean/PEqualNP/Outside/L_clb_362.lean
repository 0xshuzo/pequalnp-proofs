import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_362 : (
  ((Finset.univ : Finset (Fin 6 × Fin 6 × Fin 6)).filter (fun t =>
      t.2.1 < t.2.2 ∧ (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) t.2.1 ≠ (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
      ¬ ((![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) t.1 = (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) t.2.1 ∨ (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) t.1 = (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) t.2.2))).card = 0
  ∧
  ((Finset.univ : Finset (Fin 6 × Fin 6 × Fin 6)).filter (fun t =>
      t.2.1 < t.2.2 ∧ (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) t.2.1 ≠ (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
      ¬ ((![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) t.1 = (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) t.2.1 ∨ (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) t.1 = (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) t.2.2))).card = 12
  ) := by
  decide +kernel
