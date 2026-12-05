import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_363 : (((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p =>
    p.1 < p.2 ∧ ((![0, 2, 1, 1] : Fin 4 → ℕ) p.1 ≠ (![0, 2, 1, 1] : Fin 4 → ℕ) p.2))).sum
  (fun p => (![1, 1, -1, -1] : Fin 4 → ℤ) p.1 * (![1, 1, -1, -1] : Fin 4 → ℤ) p.2) = -3
∧
((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p =>
    p.1 < p.2 ∧ ((![0, 2, 1, 1] : Fin 4 → ℕ) p.1 = (![0, 2, 1, 1] : Fin 4 → ℕ) p.2))).sum
  (fun p => (![1, 1, -1, -1] : Fin 4 → ℤ) p.1 * (![1, 1, -1, -1] : Fin 4 → ℤ) p.2) = 1) := by
  decide
