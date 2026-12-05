import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_374 :
    (((Finset.univ : Finset (Finset (Fin 6))).filter (fun S => S.card = 4 ∧
    ({(S.filter (fun x => (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) x = 0)).card, (S.filter (fun x => (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) x = 1)).card,
      (S.filter (fun x => (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) x = 2)).card} : Multiset ℕ) = {3, 1, 0})).card = 6
∧ ((Finset.univ : Finset (Finset (Fin 6))).filter (fun S => S.card = 4 ∧
    ({(S.filter (fun x => (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) x = 0)).card, (S.filter (fun x => (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) x = 1)).card,
      (S.filter (fun x => (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) x = 2)).card} : Multiset ℕ) = {3, 1, 0})).card = 8) := by
  decide +kernel
