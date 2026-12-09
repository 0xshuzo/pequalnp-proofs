import Mathlib
namespace MatchingRectangleFloor.SpectralPrice
open Finset
variable {I J : Type} [Fintype I] [Fintype J]

def coef (X : J→I→ℚ) (f : I→ℚ) (a : J) := ∑i,X a i*f i
theorem inversion [DecidableEq I] (X : J→I→ℚ) (N : ℚ)
    (orth : ∀i j,(∑a,X a i*X a j)=if i=j then N else 0)
    (f : I→ℚ) (i : I) : (∑a,coef X f a*X a i)=N*f i := by
  classical
  unfold coef
  simp only [sum_mul]
  rw [sum_comm]
  have row (j : I) : (∑a,X a j*f j*X a i)=(if j=i then N else 0)*f j := by
    rw [←orth]
    simp only [sum_mul]
    apply sum_congr rfl
    intro a _;ring
  simp only [row,ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,ite_true]

theorem product (X : J→I→ℚ) (N : ℚ) [DecidableEq I]
    (orth : ∀i j,(∑a,X a i*X a j)=if i=j then N else 0)
    (f g : I→ℚ) : (∑a,coef X f a*coef X g a)=N*∑ i,f i*g i := by
  have row (a) : coef X f a*coef X g a=∑i,(coef X f a*X a i)*g i := by
    unfold coef;rw [mul_sum];apply sum_congr rfl;intro i _;ring
  rw [sum_congr rfl (fun a _ => row a),sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [←sum_mul,inversion X N orth]
  ring

theorem price (X : J→I→ℚ) (N : ℚ) [DecidableEq I]
    (orth : ∀i j,(∑a,X a i*X a j)=if i=j then N else 0)
    (P : I→I→ℚ) (sym : ∀i j,P i j=P j i) (lam : J→ℚ)
    (diag : ∀a i,(∑j,X a j*P i j)=lam a*X a i) (f : I→ℚ) :
    (∑a,lam a*(coef X f a)^2)=N*∑i,∑j,P i j*f i*f j := by
  let g := fun i => ∑j,P i j*f j
  have step (a : J) : coef X g a=lam a*coef X f a := by
    simp only [coef,g,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    have part (i : I) : X a i*(P i j*f j)=(X a i*P j i)*f j := by rw [sym i j];ring
    simp only [part,←sum_mul,diag];ring
  have p := product X N orth f g
  simp only [step] at p
  have row (i : I) : f i*g i=∑j,P i j*f i*f j := by
    simp only [g,mul_sum]
    apply sum_congr rfl
    intro j _;ring
  simp only [row] at p
  rw [←p]
  apply sum_congr rfl
  intro a _;ring

/-- Extract the top coefficient and the uniform residual spectral gap
without introducing square roots. -/
theorem gap_bound [DecidableEq J] (star : J) (lam F : J→ℚ)
    (unit : lam star=1) (gap : ∀a,a≠star→3*lam a≤1) :
    3*(∑a,lam a*(F a)^2) ≤ (∑a,(F a)^2)+2*(F star)^2 := by
  classical
  have each (a : J) : 3*(lam a*(F a)^2) ≤ (F a)^2+(if a=star then 2*(F star)^2 else 0) := by
    by_cases e : a=star
    · subst a;simp [unit];ring_nf
    · simp only [if_neg e,add_zero]
      simpa only [mul_one,one_mul,mul_assoc] using mul_le_mul_of_nonneg_right (gap a e) (sq_nonneg (F a))
  have z := sum_le_sum (s:=univ) (fun a _ => each a)
  simpa only [←mul_sum,sum_add_distrib,Finset.sum_ite_eq',mem_univ,if_true] using z

/-- Scalar form of the row-and-column comparison, with a top amplitude a,
residual variance K/3 and row-indicator efficiency R. -/
theorem both_shores (a x y K C R : ℝ) (k : 0≤K) (cn : 0≤C) (rn : 0≤R)
    (top : x^2≤C*R) (rest : 3*y^2≤C*K) :
    3*(a*x+y)^2 ≤ C*(K+a^2)*(3*R+1) := by
  by_cases zero : K=0
  · subst K
    have yy : y=0 := by nlinarith only [rest,sq_nonneg y]
    rw [yy,add_zero,zero_add]
    have h := mul_le_mul_of_nonneg_left top (sq_nonneg a)
    nlinarith only [h,mul_nonneg cn (sq_nonneg a)]
  · have kp := lt_of_le_of_ne k (Ne.symm zero)
    apply le_of_mul_le_mul_left (a:=K) _ kp
    have wide := mul_nonneg k (sub_nonneg.mpr top)
    have h := mul_nonneg (add_nonneg k (sq_nonneg a)) (add_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤3) wide) (sub_nonneg.mpr rest))
    nlinarith only [h,sq_nonneg (K*x-a*y)]
end MatchingRectangleFloor.SpectralPrice
