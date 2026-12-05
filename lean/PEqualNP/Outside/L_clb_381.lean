import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_381 :
    ((Finset.univ : Finset (Finset (Fin 6))).filter (fun S => S.card = 6 ∧
        ({(S.filter (fun x => (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) x = 0)).card, (S.filter (fun x => (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) x = 1)).card,
          (S.filter (fun x => (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) x = 2)).card} : Multiset ℕ) = {3, 3, 0})).card = 1
    ∧ ((Finset.univ : Finset (Finset (Fin 6))).filter (fun S => S.card = 6 ∧
        ({(S.filter (fun x => (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) x = 0)).card, (S.filter (fun x => (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) x = 1)).card,
          (S.filter (fun x => (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) x = 2)).card} : Multiset ℕ) = {4, 1, 1})).card = 1
    ∧ ((Finset.univ : Finset (Finset (Fin 6))).filter (fun S => S.card = 6 ∧
        ({(S.filter (fun x => (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) x = 0)).card, (S.filter (fun x => (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) x = 1)).card,
          (S.filter (fun x => (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) x = 2)).card} : Multiset ℕ) = {4, 1, 1})).card = 0
    ∧ ((Finset.univ : Finset (Finset (Fin 6))).filter (fun S => S.card = 6 ∧
        ({(S.filter (fun x => (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) x = 0)).card, (S.filter (fun x => (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) x = 1)).card,
          (S.filter (fun x => (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) x = 2)).card} : Multiset ℕ) = {3, 3, 0})).card = 0 := by
  decide +kernel
