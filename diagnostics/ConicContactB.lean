import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_239.ConicContact

open Polynomial
noncomputable section

theorem polar (A B C : ℝ[X]) :
    4*(A^3+B^3-2*C^3)+(2*C-A-B)^3 =
      3*(A+B)*((A-B)^2-2*C*(2*C-A-B)) := by ring

theorem sextic (U V : ℝ[X]) :
    (V^2+U*V-U^2)^3+(V^2-U*V-U^2)^3-2*(V^2)^3 = -2*U^6 := by ring

private theorem remove_four (F : ℝ[X]) : F = Polynomial.C (1/4:ℝ)*(4*F) := by
  have unit : (Polynomial.C (1/4:ℝ) : ℝ[X])*4 = 1 := by
    have h : (4 : ℝ[X]) = Polynomial.C (4:ℝ) := (Polynomial.C_eq_natCast 4).symm
    rw [h,←map_mul]
    norm_num
  rw [← mul_assoc,unit,one_mul]

theorem physical (A B C : ℝ[X]) (rel : (A-B)^2=2*C*(2*C-A-B))
    (nz : 2*C-A-B ≠ 0) (x : ℝ) :
    rootMultiplicity x (A^3+B^3-2*C^3) = 3*rootMultiplicity x (2*C-A-B) := by
  let K := 2*C-A-B
  have hn : K ≠ 0 := nz
  have eq : A^3+B^3-2*C^3 = Polynomial.C (-(1/4:ℝ))*K^3 := by
    have eq0 := polar A B C
    rw [rel,sub_self,mul_zero] at eq0
    have ee : 4*(A^3+B^3-2*C^3) = -K^3 := by
      dsimp [K]
      linear_combination eq0
    calc A^3+B^3-2*C^3 = Polynomial.C (1/4:ℝ)*(4*(A^3+B^3-2*C^3)) := remove_four _
         _ = _ := by rw [ee,map_neg]; ring
  have hC : (Polynomial.C (-(1/4:ℝ)) : ℝ[X]) ≠ 0 := by simp
  have hv : ¬(Polynomial.C (-(1/4:ℝ)) : ℝ[X]).IsRoot x := by
    simp [Polynomial.IsRoot]
  have step (n : ℕ) : rootMultiplicity x (K^n) = n*rootMultiplicity x K := by
    induction n with
    | zero => simp [rootMultiplicity_eq_zero]
    | succ n ih =>
      rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hn) hn),ih,Nat.succ_mul]
  rw [eq,rootMultiplicity_mul (mul_ne_zero hC (pow_ne_zero 3 hn)),rootMultiplicity_eq_zero hv,zero_add,step]

theorem near (A B C D : ℝ[X]) (k : D^8 ∣ 2*C-A-B)
    (q : D^22 ∣ (A-B)^2-2*C*(2*C-A-B)) : D^22 ∣ A^3+B^3-2*C^3 := by
  obtain ⟨u,hu⟩ := k
  obtain ⟨v,hv⟩ := q
  refine ⟨(Polynomial.C (1/4 : ℝ))*(3*(A+B)*v-D^2*u^3),?_⟩
  have g := polar A B C
  rw [hv,hu] at g
  calc A^3+B^3-2*C^3 = Polynomial.C (1/4:ℝ)*(4*(A^3+B^3-2*C^3)) := remove_four _
       _ = _ := by linear_combination Polynomial.C (1/4:ℝ)*g

end
end PEqualNP.Outside.L_gct_239.ConicContact
