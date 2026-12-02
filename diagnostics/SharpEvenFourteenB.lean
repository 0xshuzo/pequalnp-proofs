import PEqualNP.Defs
namespace PEqualNP.Outside.SharpEven239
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
def f0 : ℝ[X] := four 19 17 36 0 1 1 (-1) (-1)
def f1 : ℝ[X] := four 24 12 35 1 1 1 (-1) (-1)
def f2 : ℝ[X] := four 28 8 33 3 1 1 (-1) (-1)
def F : ℝ[X] := (3450485156250)*f0^3+(-13163385546875)*f1^3+(49610824565269)*f2^3
def Q : ℝ[X] := (-3450485156250)*X^94+
  (-48306792187500)*X^93+
  (-362300941406250)*X^92+
  (-1919108301953125)*X^91+
  (-8027867274218750)*X^90+
  (-28181601336328125)*X^89+
  (-86247067353125000)*X^88+
  (-236152751710937500)*X^87+
  (-589355337079687500)*X^86+
  (-1359240960588627769)*X^85+
  (-2927851654720476266)*X^84+
  (-5939499631508259495)*X^83+
  (-11423608781076863140)*X^82+
  (-20945407829487996470)*X^81+
  (-36778116759648794610)*X^80+
  (-62084573538189543460)*X^79+
  (-101090673810692452520)*X^78+
  (-159228513066623968140)*X^77+
  (-243224622650924929070)*X^76+
  (-361108836830525737060)*X^75+
  (-522122442941238584760)*X^74+
  (-736510301279085997420)*X^73+
  (-1015190170880572428140)*X^72+
  (-1369302857928626947920)*X^71+
  (-1809658138883382725135)*X^70+
  (-2346102687339746543560)*X^69+
  (-2986846366736200972320)*X^68+
  (-3737791156841915899390)*X^67+
  (-4601911661619776881145)*X^66+
  (-5578736777536989318210)*X^65+
  (-6663978140450894876110)*X^64+
  (-7849342259625979627220)*X^63+
  (-9122550140284835881890)*X^62+
  (-10467571677980713900620)*X^61+
  (-11865063800106768067353)*X^60+
  (-13292983357121115922362)*X^59+
  (-14727330541966465543010)*X^58+
  (-16142968423058818395595)*X^57+
  (-17514460552781877110685)*X^56+
  (-18816871995170138798030)*X^55+
  (-20026488729487017435205)*X^54+
  (-21121424394289229697585)*X^53+
  (-22082099240497640882470)*X^52+
  (-22891591454044152036110)*X^51+
  (-23535873631792018313130)*X^50+
  (-24003955809152784830730)*X^49+
  (-24287960495599906789035)*X^48+
  (-24383154797557754643720)*X^47+
  (-24287960495599906789035)*X^46+
  (-24003955809152784830730)*X^45+
  (-23535873631792018313130)*X^44+
  (-22891591454044152036110)*X^43+
  (-22082099240497640882470)*X^42+
  (-21121424394289229697585)*X^41+
  (-20026488729487017435205)*X^40+
  (-18816871995170138798030)*X^39+
  (-17514460552781877110685)*X^38+
  (-16142968423058818395595)*X^37+
  (-14727330541966465543010)*X^36+
  (-13292983357121115922362)*X^35+
  (-11865063800106768067353)*X^34+
  (-10467571677980713900620)*X^33+
  (-9122550140284835881890)*X^32+
  (-7849342259625979627220)*X^31+
  (-6663978140450894876110)*X^30+
  (-5578736777536989318210)*X^29+
  (-4601911661619776881145)*X^28+
  (-3737791156841915899390)*X^27+
  (-2986846366736200972320)*X^26+
  (-2346102687339746543560)*X^25+
  (-1809658138883382725135)*X^24+
  (-1369302857928626947920)*X^23+
  (-1015190170880572428140)*X^22+
  (-736510301279085997420)*X^21+
  (-522122442941238584760)*X^20+
  (-361108836830525737060)*X^19+
  (-243224622650924929070)*X^18+
  (-159228513066623968140)*X^17+
  (-101090673810692452520)*X^16+
  (-62084573538189543460)*X^15+
  (-36778116759648794610)*X^14+
  (-20945407829487996470)*X^13+
  (-11423608781076863140)*X^12+
  (-5939499631508259495)*X^11+
  (-2927851654720476266)*X^10+
  (-1359240960588627769)*X^9+
  (-589355337079687500)*X^8+
  (-236152751710937500)*X^7+
  (-86247067353125000)*X^6+
  (-28181601336328125)*X^5+
  (-8027867274218750)*X^4+
  (-1919108301953125)*X^3+
  (-362300941406250)*X^2+
  (-48306792187500)*X^1+
  (-3450485156250)*X^0

theorem factor : F=(X-C 1)^14*Q := by
  simp [F,Q,f0,f1,f2,four] <;> ring
theorem value : Q.eval 1 = (-644630651694964068750000 : ℝ) := by norm_num [Q]

theorem checked : F≠0 ∧ rootMultiplicity 1 F=14 := by
  classical
  have unit : ¬Q.IsRoot 1 := by change Q.eval 1≠0; rw [value]; norm_num
  have qnz : Q≠0 := fun z => unit (by simp [z])
  have px : (X-C (1:ℝ))≠0 := X_sub_C_ne_zero 1
  have stage (n : ℕ) : rootMultiplicity (1:ℝ) ((X-C 1)^n)=n := by
    induction n with
    | zero => simp [rootMultiplicity_eq_zero]
    | succ n ih =>
      rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n px) px),ih,rootMultiplicity_X_sub_C]
      simp
  have nonz := mul_ne_zero (pow_ne_zero 14 px) qnz
  rw [factor]
  exact ⟨nonz,by rw [rootMultiplicity_mul nonz,stage,rootMultiplicity_eq_zero unit,Nat.add_zero]⟩

theorem example14 :
    ∃ (s : Fin 3 → ℝ) (g : Fin 3 → ℝ[X]),
      (∀ i,s i=1 ∨ s i= -1) ∧ (∀i,(g i).support.card≤4) ∧
      (∑i,C (s i)*g i^3)≠0 ∧ rootMultiplicity 1 (∑i,C (s i)*g i^3)=14 := by
  have cube (w : ℝ) (hw : 0≤w) : ∃r:ℝ,r^3=w := by
    by_cases hz : w=0
    · exact ⟨0,by simp [hz]⟩
    have pos : 0<w := lt_of_le_of_ne hw (Ne.symm hz)
    have upper : w<(w+1)^3 := by nlinarith [sq_nonneg w,mul_nonneg (sq_nonneg w) hw]
    have cont : Continuous (fun t : ℝ => t^3) := continuous_id.pow 3
    obtain ⟨r,_,he⟩ := intermediate_value_Ioo (show (0:ℝ)≤w+1 by linarith) cont.continuousOn
      (show w∈Set.Ioo ((0:ℝ)^3) ((w+1)^3) from ⟨by simpa using pos,upper⟩)
    exact ⟨r,he⟩
  obtain ⟨r0,hr0⟩ := cube 3450485156250 (by norm_num)
  obtain ⟨r1,hr1⟩ := cube 13163385546875 (by norm_num)
  obtain ⟨r2,hr2⟩ := cube 49610824565269 (by norm_num)
  let s : Fin 3 → ℝ := ![1,-1,1]
  let g : Fin 3 → ℝ[X] := ![C r0*f0,C r1*f1,C r2*f2]
  refine ⟨s,g,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [s]
  · intro i
    fin_cases i <;> apply sparse
  · have same : (∑i,C (s i)*g i^3)=F := by
      have n3450485156250 : (C (3450485156250:ℝ) : ℝ[X])=3450485156250 := Polynomial.C_eq_natCast 3450485156250
      have n13163385546875 : (C (13163385546875:ℝ) : ℝ[X])=13163385546875 := Polynomial.C_eq_natCast 13163385546875
      have n49610824565269 : (C (49610824565269:ℝ) : ℝ[X])=49610824565269 := Polynomial.C_eq_natCast 49610824565269
      simp [Fin.sum_univ_three,s,g,F,mul_pow,←map_pow,hr0,hr1,hr2,n3450485156250,n13163385546875,n49610824565269] <;> ring
    rw [same]
    exact checked
end
end PEqualNP.Outside.SharpEven239
