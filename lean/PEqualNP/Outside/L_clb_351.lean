import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_351 : ((Finset.univ : Finset (Fin 8 × Fin 8)).filter (fun p =>
    (![0, 0, 1, 1, 2, 2, 0, 3] : Fin 8 → ℕ) p.1 ≠ 0 ∧
    (![0, 0, 1, 1, 2, 2, 0, 3] : Fin 8 → ℕ) p.2 ≠ 1 ∧
    ¬ Disjoint ({{0, p.1}, {1, p.1}} : Finset (Finset (Fin 8))) {{2, p.2}, {3, p.2}})).card = 4 := by
  decide
