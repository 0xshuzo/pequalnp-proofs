import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_370 :
    ((Finset.univ : Finset (Finset (Fin 6))).filter (fun S => S.card = 3 ∧
        ({(S.filter (fun x => (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) x = 0)).card, (S.filter (fun x => (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) x = 1)).card,
          (S.filter (fun x => (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) x = 2)).card} : Multiset ℕ) = {3, 0, 0})).card = 2
    ∧ ((Finset.univ : Finset (Finset (Fin 6))).filter (fun S => S.card = 3 ∧
        ({(S.filter (fun x => (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) x = 0)).card, (S.filter (fun x => (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) x = 1)).card,
          (S.filter (fun x => (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) x = 2)).card} : Multiset ℕ) = {3, 0, 0})).card = 4 := by
  decide +kernel
