import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_238.SmoothFourth
open Finset
/-- The order-four annihilator of four arbitrary exponential nodes. -/
theorem four_annihilator {F : Type*} [CommRing F] (a b c d : F) (e : Fin 4 → F)
    (support : ∀ i,e i=a ∨ e i=b ∨ e i=c ∨ e i=d) (w : Fin 4→F) (n : Nat) :
    let m := fun k : Nat => ∑ i : Fin 4, w i * e i^(n+k)
    m 4 - (a+b+c+d)*m 3 + (a*b+a*c+a*d+b*c+b*d+c*d)*m 2
      - (a*b*c+a*b*d+a*c*d+b*c*d)*m 1 + (a*b*c*d)*m 0 = 0 := by
  dsimp only
  simp_rw [pow_add]
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  rcases support i with h|h|h|h <;> rw [h] <;> ring

def m (e w : Fin 4 → ℝ) (n : Nat) : ℝ := ∑ i,w i*(e i)^n
def a (e : Fin 4→ℝ) := e 0+e 1+e 2+e 3
def b (e : Fin 4→ℝ) := e 0*e 1+e 0*e 2+e 0*e 3+e 1*e 2+e 1*e 3+e 2*e 3
def c (e : Fin 4→ℝ) := e 0*e 1*e 2+e 0*e 1*e 3+e 0*e 2*e 3+e 1*e 2*e 3
def d (e : Fin 4→ℝ) := e 0*e 1*e 2*e 3
theorem recurrence (e w : Fin 4→ℝ) (n : Nat) :
    m e w (n+4) - a e*m e w (n+3)+b e*m e w (n+2)-c e*m e w (n+1)+d e*m e w n=0 := by
  have H := four_annihilator (e 0) (e 1) (e 2) (e 3) e (fun i => by fin_cases i <;> simp) w n
  simpa [m,a,b,c,d] using H
def h (e : Fin 4→ℝ) : Fin 5→ℝ := ![1, a e, (a e)^2-b e,
  (a e)^3-2*a e*b e+c e, (a e)^4-3*(a e)^2*b e+(b e)^2+2*a e*c e-d e]
theorem normalized (e w : Fin 4→ℝ)
    (base : m e w 0=1) (one : m e w 1=0) (two : m e w 2=0) (three : m e w 3=0) :
    m e w 4 = -d e ∧ ∀ i : Fin 5, m e w (4+i.val) = m e w 4*h e i := by
  have r0 := recurrence e w 0
  have r1 := recurrence e w 1
  have r2 := recurrence e w 2
  have r3 := recurrence e w 3
  have r4 := recurrence e w 4
  norm_num [base,one,two,three] at r0 r1 r2 r3 r4
  have k4 : m e w 4 = -d e := by linear_combination r0
  have k5 : m e w 5 = m e w 4*(a e) := by linear_combination r1
  have k6 : m e w 6 = m e w 4*((a e)^2-b e) := by rw [k5] at r2; linear_combination r2
  have k7 : m e w 7 = m e w 4*((a e)^3-2*a e*b e+c e) := by rw [k5,k6] at r3; linear_combination r3
  have k8 : m e w 8 = m e w 4*((a e)^4-3*(a e)^2*b e+(b e)^2+2*a e*c e-d e) := by
    rw [k5,k6,k7] at r4
    linear_combination r4
  refine ⟨k4,?_⟩
  intro i
  fin_cases i <;> simp [h,k5,k6,k7,k8]

/-- Fourth contact with a constant cannot extend through the eighth cubic derivative.
The physical frequency lists may coincide, repeat, or contain negative real numbers. -/
theorem impossible (eu wu ev wv : Fin 4→ℝ) (l₀ l₁ l₂ : ℝ)
    (l0 : l₀≠0) (l1 : l₁≠0) (tot : l₀+l₁+l₂=0)
    (u0 : m eu wu 0=1) (u1 : m eu wu 1=0) (u2 : m eu wu 2=0) (u3 : m eu wu 3=0)
    (v0 : m ev wv 0=1) (v1 : m ev wv 1=0) (v2 : m ev wv 2=0) (v3 : m ev wv 3=0)
    (u4 : m eu wu 4≠0)
    (lo : ∀ i : Fin 4,l₁*m eu wu (4+i.val)+l₂*m ev wv (4+i.val)=0)
    (last : l₁*(m eu wu 8+70*(m eu wu 4)^2)+l₂*(m ev wv 8+70*(m ev wv 4)^2)=0) : False := by
  obtain ⟨qu,hu⟩ := normalized eu wu u0 u1 u2 u3
  obtain ⟨qv,hv⟩ := normalized ev wv v0 v1 v2 v3
  have sum : l₁*m eu wu 4 + l₂*m ev wv 4=0 := by simpa using lo 0
  have unit : l₁*m eu wu 4≠0 := mul_ne_zero l1 u4
  have same (i : Fin 4) : h eu (i.castLE (by decide))=h ev (i.castLE (by decide)) := by
    have low := lo i
    have huid : m eu wu (4+i.val) = m eu wu 4 * h eu (i.castLE (by decide)) := hu (i.castLE (by decide))
    have hvid : m ev wv (4+i.val) = m ev wv 4 * h ev (i.castLE (by decide)) := hv (i.castLE (by decide))
    rw [huid,hvid] at low
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (l₁*m eu wu 4)*_ = 0 from ?_)).resolve_left unit
    linear_combination low - (h ev (i.castLE (by decide)))*sum
  have ea : a eu=a ev := by simpa [h] using same 1
  have eb : b eu=b ev := by have z := same 2; simp [h,ea] at z; linarith
  have ec : c eu=c ev := by have z := same 3; simp [h,ea,eb] at z; linarith
  have h8 : l₁*m eu wu 4*((h eu 4+70*m eu wu 4)-(h ev 4+70*m ev wv 4))=0 := by
    have hu8 : m eu wu 8 = m eu wu 4 * h eu 4 := hu 4
    have hv8 : m ev wv 8 = m ev wv 4 * h ev 4 := hv 4
    rw [hu8,hv8] at last
    linear_combination last-(h ev 4+70*m ev wv 4)*sum
  have eq8 := sub_eq_zero.mp ((mul_eq_zero.mp h8).resolve_left unit)
  simp [h,ea,eb,ec,qu,qv] at eq8
  have sameD : d eu=d ev := by linarith
  have mEq : m eu wu 4 = m ev wv 4 := qu.trans (by rw [sameD,qv])
  rw [←mEq,←add_mul] at sum
  have ll := (mul_eq_zero.mp sum).resolve_right u4
  exact l0 (by linarith)
end PEqualNP.Outside.L_gct_238.SmoothFourth
