import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_10008.AreaDiagonal
open Matrix
open scoped BigOperators
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

theorem recovery (N H U V : Matrix I I K) (fact : U*V=N) (inv : N*H=1)
    (t : I) (c : K) (legal : ∀ i j, U i t≠0 → V t j≠0 → H j i=c) :
    c * (∑ j, V t j) * (∑ i, U i t)=1 := by
  let W := V*H
  have left : U*W=1 := by change U*(V*H)=1; rw [← Matrix.mul_assoc,fact,inv]
  have right : W*U=1 := mul_eq_one_comm.mp left
  have owner (i : I) (hi : U i t≠0) : W t i=c * ∑ j,V t j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change V t j * H j i = c * V t j
    by_cases hj : V t j=0
    · simp [hj]
    · rw [legal i j hi hj,mul_comm]
  have area : (W*U) t t=(c * ∑ j,V t j) * ∑ i,U i t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change W t i * U i t = (c * ∑ j,V t j) * U i t
    by_cases hi : U i t=0
    · simp [hi]
    · rw [owner i hi]
  rw [← area,right]
  simp

theorem insufficient {T : Type*} [Fintype T]
    (N H U V : Matrix I I ℚ) (fact : U*V=N) (inv : N*H=1) (t : T → I)
    (legal : ∀ s i j, U i (t s)≠0 → V (t s) j≠0 → H j i=(1/25:ℚ))
    (cap : Fintype.card T ≤ 17)
    (covers : 775 ≤ ∑ s, (∑ j,V (t s) j) * ∑ i,U i (t s)) : False := by
  have area (s : T) : (∑ j,V (t s) j) * ∑ i,U i (t s)=25 := by
    have q := recovery N H U V fact inv (t s) (1/25) (legal s)
    linear_combination 25*q
  simp only [area,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at covers
  have bound : (Fintype.card T:ℚ)≤17 := by exact_mod_cast cap
  linarith
end PEqualNP.Outside.L_meta_10008.AreaDiagonal
