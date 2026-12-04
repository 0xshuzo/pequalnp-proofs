import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_239_aux.CommonPair
open Polynomial
noncomputable section
set_option maxHeartbeats 0

theorem samePairJets (x h : ℝ)
    (j9 : 70*h^2 - 98*h - 30*x + 37 = 0)
    (j11 : 420*h^2 - 200*h*x - 570*h - 80*x + 213 = 0) :
    100*x = 9 ∨ 60*x = 11 := by
  have prod : (9-100*x)*(2*h-1)=0 := by linear_combination j11 - 6*j9
  obtain a | b := mul_eq_zero.mp prod
  · left; linarith
  · right
    have hh : h = 1/2 := by linarith
    rw [hh] at j9
    linarith

theorem equalNine (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (q : 100*a^2*b^2=9*(a^2+b^2)^2) : b=3*a ∨ a=3*b := by
  have z : ((3*a-b)*(3*a+b))*((a-3*b)*(a+3*b))=0 := by linear_combination -q
  rcases mul_eq_zero.mp z with z | z
  · rcases mul_eq_zero.mp z with e | e <;> first | left; linarith | exfalso; linarith
  · rcases mul_eq_zero.mp z with e | e <;> first | right; linarith | exfalso; linarith

def oddArm {R : Type*} [CommRing R] (w x : R) :=
  2*w*(1+w^2)*(x^3-x)+w*(5-w^2)*(x^4-1)
def evenArm {R : Type*} [CommRing R] (x : R) := 4*(x^4+1-x^3-x)
def thirdArm {R : Type*} [CommRing R] (w x : R) := 2*w*(x^3-x)+5*w*(x^4-1)
def cubeSum {R : Type*} [CommRing R] (w x : R) :=
  (oddArm w x + evenArm x)^3 - (-oddArm w x + evenArm x)^3 - 2*thirdArm w x^3

theorem controlFactor {R : Type*} [CommRing R] (w x : R) (hw : w^4=3) :
    cubeSum w x = (x-1)^11*(6*w*(2-w^2)*(x+1)) := by
  unfold cubeSum oddArm evenArm thirdArm
  linear_combination (-2*w*(x-1)^5*(x+1)^3*
    (w^4*(x-1)^4+w^2*(-15*x^4+24*x^3-18*x^2+24*x-15)+
      78*x^4+48*x^3+180*x^2+48*x+78))*hw

theorem controlOrder (w : ℝ) (hw : w^4=3) :
    cubeSum (C w) (X : ℝ[X]) ≠ 0 ∧ rootMultiplicity 1 (cubeSum (C w) X)=11 := by
  classical
  have hwC : (C w : ℝ[X])^4 = 3 := by rw [← map_pow, hw]; exact Polynomial.C_eq_natCast 3
  have w0 : w ≠ 0 := by intro h; rw [h] at hw; norm_num at hw
  have ws : 2-w^2 ≠ 0 := by
    intro h
    have a : w^2=2 := by linarith
    have b : w^4=4 := by calc
      w^4 = (w^2)^2 := by ring
      _ = 4 := by rw [a]; norm_num
    linarith
  let Q : ℝ[X] := 6*C w*(2-(C w)^2)*(X+1)
  have ur : ¬Q.IsRoot 1 := by
    change eval 1 (6*C w*(2-(C w)^2)*(X+1))≠0
    simp [w0,ws]
  have nz : Q ≠ 0 := fun h => ur (by simp [h])
  have px : (X-C (1:ℝ))≠0 := X_sub_C_ne_zero 1
  have stage (n : ℕ) : rootMultiplicity (1:ℝ) ((X-C 1)^n)=n := by
    induction n with
    | zero => simp [rootMultiplicity_eq_zero]
    | succ n ih =>
      rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n px) px),ih,rootMultiplicity_X_sub_C]
      simp
  have idn : cubeSum (C w) (X : ℝ[X]) = (X-C 1)^11*Q := by
    simpa [Q] using controlFactor (C w) (X : ℝ[X]) hwC
  have nonz := mul_ne_zero (pow_ne_zero 11 px) nz
  rw [idn]
  exact ⟨nonz,by rw [rootMultiplicity_mul nonz,stage,rootMultiplicity_eq_zero ur,Nat.add_zero]⟩
end
end PEqualNP.Outside.L_gct_239_aux.CommonPair
