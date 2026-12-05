import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_388 : (
  (Finset.univ : Finset (Equiv.Perm (Fin 3))).sum (fun σ =>
      ((![3, 3, 0] : Fin 3 → ℕ) (σ 0)).choose 2 * ((![3, 3, 0] : Fin 3 → ℕ) (σ 1)).choose 1 * ((![3, 3, 0] : Fin 3 → ℕ) (σ 2)).choose 0) = 18
  ∧ (Finset.univ : Finset (Equiv.Perm (Fin 3))).sum (fun σ => ((![3, 3, 0] : Fin 3 → ℕ) (σ 0)).choose 3) = 4
  ∧ (Finset.univ : Finset (Equiv.Perm (Fin 3))).sum (fun σ =>
      ((![4, 1, 1] : Fin 3 → ℕ) (σ 0)).choose 2 * ((![4, 1, 1] : Fin 3 → ℕ) (σ 1)).choose 1 * ((![4, 1, 1] : Fin 3 → ℕ) (σ 2)).choose 0) = 12
  ∧ (Finset.univ : Finset (Equiv.Perm (Fin 3))).sum (fun σ => ((![4, 1, 1] : Fin 3 → ℕ) (σ 0)).choose 3) = 8
  ) := by
  decide +kernel
