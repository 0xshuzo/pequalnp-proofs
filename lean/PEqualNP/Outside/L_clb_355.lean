import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_355 : (
  ∀ w w' : Fin 8, (![0, 0, 0, 0, 1, 1, 0, 3] : Fin 8 → ℕ) w ≠ 0 →
    (![0, 0, 0, 0, 1, 1, 0, 3] : Fin 8 → ℕ) w' ≠ 0 →
      Disjoint ({{0, w}, {1, w}} : Finset (Finset (Fin 8))) {{2, w'}, {3, w'}}
  ) := by
  decide +kernel
