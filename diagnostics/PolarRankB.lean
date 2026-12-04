import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_238.PolarRank
open Matrix
variable {K : Type*} [Field K]

theorem det_through_three (A : Matrix (Fin 4) (Fin 3) K) (B : Matrix (Fin 3) (Fin 4) K) :
    (A*B).det=0 := by
  by_contra hn
  have inv : IsUnit (A*B) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
  have full := Matrix.mulVec_surjective_iff_rank_eq_card.mp (Matrix.mulVec_surjective_iff_isUnit.mpr inv)
  have upper := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  simp at full upper
  omega

def first (a c e : K) : Matrix (Fin 4) (Fin 4) K :=
  !![0,0,2*a,0; 0,0,c,-a; a,c,2*e,0; 0,-a,0,0]
def middle (a c e : K) : Matrix (Fin 4) (Fin 4) K :=
  !![0,2*a,0,c; 0,c,0,0; c,2*e,0,0; -a,0,-c,-e]
def last (a c e : K) : Matrix (Fin 4) (Fin 4) K :=
  !![2*a,c,e,0; c,0,0,-e; 2*e,0,0,0; 0,-e,0,0]

set_option maxHeartbeats 0 in
theorem minors (a c e : K) : (first a c e).det=2*a^4 ∧
    (middle a c e).det= -c^4 ∧ (last a c e).det=2*e^4 := by
  have s00 : (0 : Fin 4).succAbove (0:Fin 3) = 1 := by decide
  have s01 : (0 : Fin 4).succAbove (1:Fin 3) = 2 := by decide
  have s02 : (0 : Fin 4).succAbove (2:Fin 3) = 3 := by decide
  have s10 : (1 : Fin 4).succAbove (0:Fin 3) = 0 := by decide
  have s11 : (1 : Fin 4).succAbove (1:Fin 3) = 2 := by decide
  have s12 : (1 : Fin 4).succAbove (2:Fin 3) = 3 := by decide
  have s20 : (2 : Fin 4).succAbove (0:Fin 3) = 0 := by decide
  have s21 : (2 : Fin 4).succAbove (1:Fin 3) = 1 := by decide
  have s22 : (2 : Fin 4).succAbove (2:Fin 3) = 3 := by decide
  have s30 : (3 : Fin 4).succAbove (0:Fin 3) = 0 := by decide
  have s31 : (3 : Fin 4).succAbove (1:Fin 3) = 1 := by decide
  have s32 : (3 : Fin 4).succAbove (2:Fin 3) = 2 := by decide
  refine ⟨?_,?_,?_⟩ <;>
    rw [Matrix.det_succ_row_zero,Fin.sum_univ_four] <;>
    norm_num [first,middle,last, Matrix.det_fin_three, Matrix.submatrix_apply,s00,s01,s02,s10,s11,s12,s20,s21,s22,s30,s31,s32] <;> ring

theorem rigid (a c e : K) (two : (2:K)≠0)
    (ha : (first a c e).det=0) (hc : (middle a c e).det=0) (he : (last a c e).det=0) :
    a=0 ∧ c=0 ∧ e=0 := by
  obtain ⟨x,y,z⟩ := minors a c e
  rw [x] at ha
  rw [y] at hc
  rw [z] at he
  simp [two] at ha hc he
  exact ⟨ha,hc,he⟩

end PEqualNP.Outside.L_gct_238.PolarRank
