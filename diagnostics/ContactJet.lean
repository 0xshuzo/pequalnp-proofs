import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_239.ContactJet
open Polynomial
noncomputable section

theorem leading (r : ℕ) (positive : 0 < r) (t : ℝ) (q d e : ℝ[X])
    (unit : q.eval 0 ≠ 0)
    (divides : X^(2*r+1) ∣
      C t*(q+X^r*d)^3 + C (1-t)*q^3 -
      (q+C t*X^r*d+(X^r)^2*e)^3) :
    q.eval 0 * e.eval 0 = t*(1-t)*(d.eval 0)^2 := by
  let j : ℝ[X] := X^r
  let a := q+C t*j*d
  let k := 3*C t*(1-C t)*a*d^2 + C t*(1-C t)*(1-2*C t)*j*d^3 -
           3*a^2*e - 3*a*j^2*e^2 - j^4*e^3
  have ident :
      C t*(q+j*d)^3 + C (1-t)*q^3 - (a+j^2*e)^3 = j^2*k := by
    simp only [a,k,map_sub,map_one]
    ring
  obtain ⟨w, hw⟩ := divides
  have hpow : (X : ℝ[X])^(2*r+1) = j^2*X := by
    rw [pow_succ]
    simp [j,← pow_mul,Nat.mul_comm]
  have cancel : j^2*k=j^2*(X*w) := by
    rw [←ident]
    simpa only [j,a,hpow,mul_assoc] using hw
  have jnz : j^2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ X_ne_zero)
  have kp : k=X*w := mul_left_cancel₀ jnz cancel
  have v := congrArg (Polynomial.eval (0:ℝ)) kp
  have jzero : j.eval 0=0 := by simp [j,ne_of_gt positive]
  have azero : a.eval 0=q.eval 0 := by simp [a,jzero]
  simp [k,eval_sub,eval_add,eval_mul,eval_pow,azero,jzero] at v
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show q.eval 0 * (q.eval 0*e.eval 0-t*(1-t)*(d.eval 0)^2)=0 by
    linear_combination (-1/3:ℝ)*v)).resolve_left unit

theorem factorial_eight (m d e t : ℝ)
    (h : m * (e / 40320) = t*(1-t)*(d/24)^2) :
    m*e=70*t*(1-t)*d^2 := by linear_combination 40320*h

end
end PEqualNP.Outside.L_gct_239.ContactJet
