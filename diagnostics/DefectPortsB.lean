import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10008.DefectPorts
open LinearMap Module
variable {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]

def swapKer (u : B →ₗ[K] A) (v : A →ₗ[K] B) :
    ker (LinearMap.id - u.comp v) ≃ₗ[K] ker (LinearMap.id - v.comp u) where
  toFun x := ⟨v x, by
    have hx : (x : A) - u (v x) = 0 := x.property
    change v x - v (u (v x)) = 0
    rw [← sub_eq_zero.mp hx, sub_self]⟩
  invFun y := ⟨u y, by
    have hy : (y : B) - v (u y) = 0 := y.property
    change u y - u (v (u y)) = 0
    rw [← sub_eq_zero.mp hy, sub_self]⟩
  left_inv x := by
    apply Subtype.ext
    have hx : (x : A) - u (v x) = 0 := x.property
    exact (sub_eq_zero.mp hx).symm
  right_inv y := by
    apply Subtype.ext
    have hy : (y : B) - v (u y) = 0 := y.property
    exact (sub_eq_zero.mp hy).symm
  map_add' x y := Subtype.ext (v.map_add (x : A) (y : A))
  map_smul' c x := Subtype.ext (v.map_smul c (x : A))

theorem defectPrice [FiniteDimensional K A] [FiniteDimensional K B]
    (u : B →ₗ[K] A) (v : A →ₗ[K] B) (k : ℕ)
    (h : finrank K (range (LinearMap.id - u.comp v)) ≤ k) :
    finrank K A + finrank K (range (LinearMap.id - v.comp u)) ≤ k + finrank K B := by
  have hr := (swapKer u v).finrank_eq
  have ha := (LinearMap.id - u.comp v).finrank_range_add_finrank_ker
  have hb := (LinearMap.id - v.comp u).finrank_range_add_finrank_ker
  omega

end PEqualNP.Outside.L_meta_10008.DefectPorts

namespace PEqualNP.Outside.L_meta_10008.DefectPorts
open Matrix LinearMap Module
variable {K I J : Type} [Field K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem mapSub (A B : Matrix I J K) :
    (A-B).mulVecLin = A.mulVecLin - B.mulVecLin := by
  apply LinearMap.ext
  intro x
  exact Matrix.sub_mulVec A B x

def correction (A : Matrix I J K) (B : Matrix J I K) : Matrix I I K :=
  (1 : Matrix I I K) - (A*B : Matrix I I K)

private theorem mapped (A : Matrix I J K) (B : Matrix J I K) :
    (correction A B).mulVecLin = LinearMap.id - A.mulVecLin.comp B.mulVecLin := by
  unfold correction
  rw [mapSub,Matrix.mulVecLin_one,Matrix.mulVecLin_mul]

theorem matrixPrice (A : Matrix I J K) (B : Matrix J I K) (k : ℕ)
    (h : (correction A B).rank ≤ k) :
    Fintype.card I + (correction B A).rank ≤ k + Fintype.card J := by
  change finrank K (range (correction A B).mulVecLin) ≤ k at h
  rw [mapped] at h
  have h' := defectPrice A.mulVecLin B.mulVecLin k h
  rw [← mapped B A] at h'
  change Fintype.card I + finrank K (range (correction B A).mulVecLin) ≤ _
  simpa only [Module.finrank_pi] using h'

theorem crossed_rank (P : Matrix J J K) (t f e : J) (h w : K)
    (diag : P t t=1-w*h) (te : P t e= -w) (ft : P f t= -h) (fe : P f e= -1) :
    2 ≤ P.rank := by
  let B := P.submatrix (![t,f]) (![t,e])
  have det : B.det = -1 := by
    rw [Matrix.det_fin_two]
    change P t t * P f e - P t e * P f t = -1
    rw [diag,te,ft,fe]
    ring
  have inv : IsUnit B := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (by rw [det]; simp))
  have full := Matrix.mulVec_surjective_iff_rank_eq_card.mp (Matrix.mulVec_surjective_iff_isUnit.mpr inv)
  have bd := P.rank_submatrix_le (![t,f]) (![t,e])
  change B.rank ≤ P.rank at bd
  rw [full] at bd
  simpa using bd

theorem physical_cross (N H : Matrix I I K) (U : Matrix I J K) (V : Matrix J I K)
    (orth : N*H=1) (fact : U*V=N) (t e f : J) (p l : I)
    (te : t≠e) (ft : f≠t) (fe : f≠e)
    (leg : ∀ i j, U i t ≠ 0 → V t j ≠ 0 → H j i = 1)
    (hitp : U p t ≠ 0) (hitl : V t l ≠ 0)
    (portp : ∀ i, U i e=if p=i then 1 else 0)
    (portl : ∀ j, V f j=if l=j then 1 else 0) :
    Fintype.card I + 2 ≤ Fintype.card J := by
  classical
  let W := V*H
  let h := ∑ i, U i t
  let w := ∑ j, V t j
  have left : U*W=1 := by
    change U*(V*H)=1
    rw [← Matrix.mul_assoc,fact,orth]
  have budget := matrixPrice U W 0 (by simp [correction,left])
  let D := correction W U
  have row (i : I) (hi : U i t≠0) : W t i=w := by
    apply Finset.sum_congr rfl
    intro j _
    change V t j * H j i = V t j
    by_cases hj : V t j=0
    · simp [hj]
    · simp [leg i j hi hj]
  have line (i : I) : W f i=H l i := by
    simp [W,Matrix.mul_apply,portl,Matrix.transpose_apply]
  have diag : (W*U) t t=w*h := by
    rw [Matrix.mul_apply]
    change _ = w * ∑ i, U i t
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : U i t=0
    · simp [hi]
    · rw [row i hi]
  have a : (W*U) t e=w := by
    simpa [Matrix.mul_apply,portp] using row p hitp
  have b : (W*U) f t=h := by
    apply Finset.sum_congr rfl
    intro i _
    change W f i * U i t = U i t
    rw [line i]
    by_cases hi : U i t=0
    · simp [hi]
    · simp [leg i l hi hitl]
  have c : (W*U) f e=1 := by simp [Matrix.mul_apply,portp,line,leg p l hitp hitl]
  have low := crossed_rank D t f e h w
    (by simp [D,correction,diag])
    (by simp [D,correction,Matrix.one_apply,te,a])
    (by simp [D,correction,Matrix.one_apply,ft,b])
    (by simp [D,correction,Matrix.one_apply,fe,c])
  change _ ≤ (correction W U).rank at low
  omega
end PEqualNP.Outside.L_meta_10008.DefectPorts
