import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_238_Macaulay
open scoped BigOperators

/-- A nonzero residue determinant certifies zero real kernel of an integral matrix. -/
theorem descent {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℤ)
    (modular : (A.map (Int.castRingHom (ZMod 3))).det ≠ 0)
    (v : I → ℝ) (van : (A.map (Int.castRingHom ℝ)).mulVec v = 0) : v=0 := by
  have dn : A.det ≠ 0 := by
    intro h
    apply modular
    rw [← RingHom.map_det, h, map_zero]
  have realNonzero : (A.map (Int.castRingHom ℝ)).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact_mod_cast dn
  by_contra nonzero
  exact realNonzero (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,nonzero,van⟩)

/-- A row of a Macaulay matrix may have many terms at the same monomial.
The hypothesis is the evaluated integral row before collecting those terms. -/
theorem dividedRows {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    (next : I → T → I) (w : I → T → ℤ) (v : I → ℝ)
    (rows : ∀ i, v i + 3 * ∑ t, (w i t : ℝ) * v (next i t)=0) : v=0 := by
  classical
  let A : Matrix I I ℤ := fun i j =>
    (if i=j then 1 else 0) + 3 * ∑ t, if next i t=j then w i t else 0
  have modA : A.map (Int.castRingHom (ZMod 3)) = 1 := by
    ext i j
    by_cases h : i=j <;> simp [A, Matrix.map_apply, Matrix.one_apply, h]
  apply descent A (by rw [modA,Matrix.det_one]; exact one_ne_zero) v
  funext i
  change (∑ j, ((A i j : ℤ):ℝ) * v j) = 0
  calc
    _ = v i + 3 * ∑ j, ∑ t, if next i t=j then (w i t : ℝ)*v j else 0 := by
      simp [A, apply_ite (fun z : ℤ => (z : ℝ)), add_mul, Finset.sum_add_distrib, mul_assoc,
        Finset.sum_mul, Finset.mul_sum, ite_mul]
    _ = _ := by rw [Finset.sum_comm]; simpa using rows i

end PEqualNP.Outside.L_gct_238_Macaulay
