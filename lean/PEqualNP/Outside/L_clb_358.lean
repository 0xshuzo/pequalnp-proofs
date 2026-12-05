import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_358 :
  ((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p =>
      1 < p.1 ∧ 1 < p.2 ∧ p.1 ≠ p.2 ∧
      (({{0, 1}, {1, p.1}, {p.1, p.2}, {p.2, 0}} : Finset (Finset (Fin 6))) ∩ ({{2, 4}, {2, 5}, {3, 4}, {3, 5}} : Finset (Finset (Fin 6)))).Nonempty)).card = 8
  ∧ ∀ c d : Fin 6, 1 < c → 1 < d → c ≠ d →
      (({{0, 1}, {1, c}, {c, d}, {d, 0}} : Finset (Finset (Fin 6))) ∩ ({{2, 4}, {2, 5}, {3, 4}, {3, 5}} : Finset (Finset (Fin 6)))).card ≤ 1 := by
  decide +kernel
