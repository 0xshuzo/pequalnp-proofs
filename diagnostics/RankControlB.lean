import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_238.RankControl
open Polynomial
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def four (a b c d : ℕ) (α β γ δ : ℝ) : ℝ[X] :=
  C α*X^a+C β*X^b+C γ*X^c+C δ*X^d
theorem sparse (r : ℝ) (a b c d : ℕ) (α β γ δ : ℝ) :
    (C r*four a b c d α β γ δ).support.card≤4 := by
  classical
  let S : Finset ℕ := {a,b,c,d}
  have sub : (C r*four a b c d α β γ δ).support⊆S := by
    intro k hk
    by_contra nn
    have ne : k≠a ∧ k≠b ∧ k≠c ∧ k≠d := by simpa [S] using nn
    have h := Polynomial.mem_support_iff.mp hk
    apply h
    rw [coeff_C_mul]
    simp [four,coeff_add,coeff_C_mul_X_pow,ne.1,ne.2.1,ne.2.2.1,ne.2.2.2]
  have ca := Finset.card_insert_le a ({b,c,d}:Finset ℕ)
  have cb := Finset.card_insert_le b ({c,d}:Finset ℕ)
  have cc := Finset.card_insert_le c ({d}:Finset ℕ)
  have sm := Finset.card_le_card sub
  change _≤(insert a (insert b (insert c {d})):Finset ℕ).card at sm
  simp only [Finset.card_singleton] at cc
  omega

def P : ℝ[X] := four 5 4 2 1 1 (-2) 2 (-1)
def Q : ℝ[X] := four 6 4 2 0 1 (-3) 3 (-1)
def H : ℝ[X] := four 6 5 1 0 (-2) 3 (-3) 2
def F : ℝ[X] := -600*P^3+25*Q^3+8*H^3
def tailFactor : ℝ[X] := -3*(X+1)^3*(13*X^2+34*X+13)
theorem identity : H=3*P-2*Q ∧ F=tailFactor*(X-C 1)^13 := by
  have two : (C (2:ℝ):ℝ[X])=2 := Polynomial.C_eq_natCast 2
  have three : (C (3:ℝ):ℝ[X])=3 := Polynomial.C_eq_natCast 3
  constructor <;> simp [H,P,Q,F,four,tailFactor,two,three] <;> ring
theorem checked : F≠0 ∧ rootMultiplicity 1 F=13 := by
  classical
  have px : (X-C (1:ℝ))≠0 := X_sub_C_ne_zero 1
  have stage (n : ℕ) : rootMultiplicity (1:ℝ) ((X-C 1)^n)=n := by
    induction n with
    | zero => simp [rootMultiplicity_eq_zero]
    | succ n ih =>
      rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n px) px),ih,rootMultiplicity_X_sub_C]
      simp
  have val : ¬tailFactor.IsRoot 1 := by change tailFactor.eval 1 ≠ 0; norm_num [tailFactor]
  have nz : tailFactor≠0 := fun z => val (by simp [z])
  have prod := mul_ne_zero nz (pow_ne_zero 13 px)
  rw [identity.2]
  exact ⟨prod,by rw [rootMultiplicity_mul prod,rootMultiplicity_eq_zero val,stage,Nat.zero_add]⟩

/-- An exact point on the two-dimensional physical input span. -/
theorem rankControl : ∃ (s : Fin 3 → ℝ) (g : Fin 3 → ℝ[X]),
    (∀ i,s i=1 ∨ s i= -1) ∧ (∀i,(g i).support.card≤4) ∧
    (∃ u v : ℝ, g 2=C u*g 0+C v*g 1) ∧
    (∑i,C (s i)*g i^3)≠0 ∧ rootMultiplicity 1 (∑i,C (s i)*g i^3)=13 := by
  have cube (w : ℝ) (hw : 0≤w) : ∃r:ℝ,r^3=w := by
    by_cases hz : w=0
    · exact ⟨0,by simp [hz]⟩
    have pos : 0<w := lt_of_le_of_ne hw (Ne.symm hz)
    have upper : w<(w+1)^3 := by nlinarith [sq_nonneg w,mul_nonneg (sq_nonneg w) hw]
    have cont : Continuous (fun t : ℝ => t^3) := continuous_id.pow 3
    obtain ⟨r,_,he⟩ := intermediate_value_Ioo (show (0:ℝ)≤w+1 by linarith) cont.continuousOn
      (show w∈Set.Ioo ((0:ℝ)^3) ((w+1)^3) from ⟨by simpa using pos,upper⟩)
    exact ⟨r,he⟩
  obtain ⟨r,r3⟩ := cube 600 (by norm_num)
  obtain ⟨t,t3⟩ := cube 25 (by norm_num)
  have rn : r≠0 := by intro e;rw [e] at r3; norm_num at r3
  have tn : t≠0 := by intro e;rw [e] at t3; norm_num at t3
  let s : Fin 3 → ℝ := ![-1,1,1]
  let g : Fin 3 → ℝ[X] := ![C r*P,C t*Q,C 2*H]
  refine ⟨s,g,?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> simp [s]
  · intro i;fin_cases i
    · exact sparse _ _ _ _ _ _ _ _ _
    · exact sparse _ _ _ _ _ _ _ _ _
    · exact sparse _ _ _ _ _ _ _ _ _
  · refine ⟨6/r,-4/t,?_⟩
    change C 2*H=C (6/r)*(C r*P)+C (-4/t)*(C t*Q)
    rw [←mul_assoc,←mul_assoc,←map_mul,←map_mul,div_mul_cancel₀ _ rn,div_mul_cancel₀ _ tn,identity.1]
    have two : (C (2:ℝ):ℝ[X])=2 := Polynomial.C_eq_natCast 2
    have four' : (C (4:ℝ):ℝ[X])=4 := Polynomial.C_eq_natCast 4
    have six : (C (6:ℝ):ℝ[X])=6 := Polynomial.C_eq_natCast 6
    simp [two,four',six] <;> ring
  · have c25 : (C (25:ℝ):ℝ[X])=25 := Polynomial.C_eq_natCast 25
    have c600 : (C (600:ℝ):ℝ[X])=600 := Polynomial.C_eq_natCast 600
    have c2 : (C (2:ℝ):ℝ[X])=2 := Polynomial.C_eq_natCast 2
    have c8 : (C (8:ℝ):ℝ[X])=8 := Polynomial.C_eq_natCast 8
    have eq : (∑i,C (s i)*g i^3)=F := by
      simp [Fin.sum_univ_three,s,g,F,mul_pow,←map_pow,r3,t3,c25,c600,c2,c8] <;> norm_num [c8] <;> ring
    rw [eq]
    exact checked
end
end PEqualNP.Outside.L_gct_238.RankControl
