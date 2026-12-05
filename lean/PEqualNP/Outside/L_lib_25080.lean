import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25080 : (∀ (s d : ℕ) (Adj : Fin s → Fin s → Prop) (X : Fin s → Fin d → ℝ),
  (∀ v, ∑ i, X v i * X v i = 1) →
  (∀ x y, Adj x y → ∑ i, X x i * X y i ≤ -1/2) →
  ∀ u v x, Adj x u → Adj x v → ∑ i, X u i * X v i ≤ -1/2 →
  ∀ i, X x i = -(X u i + X v i)) := by
  intro s d Adj X hn hadj u v x hxu hxv huv i
  have hxu' := hadj x u hxu
  have hxv' := hadj x v hxv
  have e : ∀ j, (X x j + X u j + X v j) ^ 2 = X x j * X x j + X u j * X u j + X v j * X v j +
      2 * (X x j * X u j) + 2 * (X x j * X v j) + 2 * (X u j * X v j) := fun j => by ring
  have hsum : ∑ j, (X x j + X u j + X v j) ^ 2 = 3 + 2 * (∑ j, X x j * X u j) +
      2 * (∑ j, X x j * X v j) + 2 * (∑ j, X u j * X v j) := by
    rw [Finset.sum_congr rfl (fun j _ => e j)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hn x, hn u, hn v]
    ring
  have hle : ∑ j, (X x j + X u j + X v j) ^ 2 ≤ 0 := by rw [hsum]; linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (X x j + X u j + X v j))).mp
    (le_antisymm hle (Finset.sum_nonneg (fun j _ => sq_nonneg _))) i (Finset.mem_univ i)
  have h0 : X x i + X u i + X v i = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hz
  linarith
