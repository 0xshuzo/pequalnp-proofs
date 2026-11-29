import Mathlib

namespace RankDefect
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

end RankDefect

namespace RankDefect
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
end RankDefect
