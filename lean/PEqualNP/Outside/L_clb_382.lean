import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_382 : ((([{3, 0, 0}, {2, 1, 0}, {1, 1, 1}] : List (Multiset ℕ)).map (fun P => (((Finset.univ : Finset (Finset (Fin 6))).filter (fun S => S.card = 3 ∧
    ({(S.filter (fun x => (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) x = 0)).card, (S.filter (fun x => (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) x = 1)).card,
      (S.filter (fun x => (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) x = 2)).card} : Multiset ℕ) = P)).card : ℤ) - (((Finset.univ : Finset (Finset (Fin 6))).filter (fun S => S.card = 3 ∧
    ({(S.filter (fun x => (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) x = 0)).card, (S.filter (fun x => (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) x = 1)).card,
      (S.filter (fun x => (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) x = 2)).card} : Multiset ℕ) = P)).card : ℤ))).sum = 0
∧ (([{3, 0, 0}, {2, 1, 0}, {1, 1, 1}] : List (Multiset ℕ)).map (fun P => ((((Finset.univ : Finset (Finset (Fin 6))).filter (fun S => S.card = 3 ∧
    ({(S.filter (fun x => (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) x = 0)).card, (S.filter (fun x => (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) x = 1)).card,
      (S.filter (fun x => (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) x = 2)).card} : Multiset ℕ) = P)).card : ℤ) - (((Finset.univ : Finset (Finset (Fin 6))).filter (fun S => S.card = 3 ∧
    ({(S.filter (fun x => (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) x = 0)).card, (S.filter (fun x => (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) x = 1)).card,
      (S.filter (fun x => (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) x = 2)).card} : Multiset ℕ) = P)).card : ℤ)).natAbs)).sum = 2 * 6
∧ (([{3, 0, 0}, {2, 1, 0}, {1, 1, 1}] : List (Multiset ℕ)).map (fun P => ((Finset.univ : Finset (Finset (Fin 6))).filter (fun S => S.card = 3 ∧
    ({(S.filter (fun x => (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) x = 0)).card, (S.filter (fun x => (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) x = 1)).card,
      (S.filter (fun x => (![0, 0, 0, 1, 1, 1] : Fin 6 → ℕ) x = 2)).card} : Multiset ℕ) = P)).card)).sum = 20
∧ (([{3, 0, 0}, {2, 1, 0}, {1, 1, 1}] : List (Multiset ℕ)).map (fun P => ((Finset.univ : Finset (Finset (Fin 6))).filter (fun S => S.card = 3 ∧
    ({(S.filter (fun x => (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) x = 0)).card, (S.filter (fun x => (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) x = 1)).card,
      (S.filter (fun x => (![0, 0, 0, 0, 1, 2] : Fin 6 → ℕ) x = 2)).card} : Multiset ℕ) = P)).card)).sum = 20) := by
  decide +kernel
