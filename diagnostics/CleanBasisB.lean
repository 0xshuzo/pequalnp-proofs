import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_10008.CleanBasis
open Matrix
open scoped BigOperators

theorem impossible {J V K : Type*} [Fintype J] [Fintype V] [DecidableEq J] [Field K]
    (Q : Matrix J V K) (v : V → K) (A : Matrix J J K) (B : Matrix J V K)
    (w : J → K) (orth : Q*Q.transpose=1) (orthv : Q.mulVec v=0)
    (clean : A*B=Q) (owned : ∀ i t, A i t≠0 → (B*Q.transpose) t i=w t)
    (outside : ∃ t, B.mulVec v t=w t) : False := by
  let D := B*Q.transpose
  have left : A*D=1 := by
    change A*(B*Q.transpose)=1
    rw [← Matrix.mul_assoc,clean,orth]
  have right : D*A=1 := mul_eq_one_comm.mp left
  have factor : D*Q=B := by rw [← clean,← Matrix.mul_assoc,right,Matrix.one_mul]
  have outside_zero : B.mulVec v=0 := by
    rw [← factor,← Matrix.mulVec_mulVec,orthv]
    simp
  obtain ⟨t,wt⟩:=outside
  have zw : w t=0 := by simpa [outside_zero] using wt.symm
  have diag := congrFun (congrFun right t) t
  change (∑ i, D t i * A i t)=(1 : Matrix J J K) t t at diag
  have zer : (∑ i, D t i*A i t)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    by_cases h : A i t=0
    · simp [h]
    · have h' : D t i=0 := (owned i t h).trans zw
      simp [h']
  simpa [zer] using diag

theorem row_scalar {I K : Type*} [Fintype I] [Field K] (B N : I → K)
    (h : ∀ j, B j≠0 → N j=1) : (∑ j, B j*N j)=∑ j,B j := by
  apply Finset.sum_congr rfl
  intro j hj
  by_cases z : B j=0
  · simp [z]
  · simp [h j z]

end PEqualNP.Outside.L_meta_10008.CleanBasis
