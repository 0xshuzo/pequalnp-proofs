import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_360 :
    ([(0, 1), (0, 2), (1, 2)] : List (ℕ × ℕ)).map (fun q =>
        ((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p =>
          p.1 < p.2 ∧ ({(![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) p.1, (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) p.2} : Finset ℕ) = {q.1, q.2})).card) = [9, 0, 0]
    ∧
    ([(0, 1), (0, 2), (1, 2)] : List (ℕ × ℕ)).map (fun q =>
        ((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p =>
          p.1 < p.2 ∧ ({(![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) p.1, (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) p.2} : Finset ℕ) = {q.1, q.2})).card) = [4, 4, 1] := by
  decide +kernel
