import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_238_PhysicalRows
open Polynomial
open scoped BigOperators

theorem binJet (e k : Nat) : ((1+X : ℝ[X])^e).coeff k = (e.choose k : Nat) := by
  induction e generalizing k with
  | zero =>
    calc
      _ = ((X:ℝ[X])^0).coeff k := by simp
      _ = _ := by rw [coeff_X_pow]; cases k <;> simp
  | succ e ih =>
    rw [pow_succ,mul_add,mul_one,coeff_add]
    cases k with
    | zero => simp [ih]
    | succ k =>
      rw [coeff_mul_X,ih,ih,Nat.choose_succ_succ]
      push_cast
      ring

noncomputable def arm (c : Fin 4 → ℝ) (d : Fin 4 → Nat) : ℝ[X] :=
  ∑ i, C (c i)*X^(d i)
noncomputable def body (c : Fin 3 → Fin 4 → ℝ) (d : Fin 3 → Fin 4 → Nat) : ℝ[X] :=
  ∑ r, X^r.val*(arm (c r) (d r))^3
noncomputable def lifted (c : Fin 3 → Fin 4 → ℝ) (d : Fin 3 → Fin 4 → Nat) : ℝ[X] :=
  ∑ r, (∑ i, C (c r i)*X^(r.val+3*d r i))^3

theorem liftEq (c : Fin 3 → Fin 4 → ℝ) (d : Fin 3 → Fin 4 → Nat) :
    lifted c d=(body c d).comp (X^3) := by
  classical
  simp only [lifted,body,sum_comp,mul_comp,pow_comp,X_comp,arm,C_comp]
  apply Finset.sum_congr rfl
  intro r _
  have h : (∑ i, C (c r i) * X^(r.val+3*d r i)) =
      X^r.val * ∑ i, C (c r i)*(X^3)^(d r i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add,pow_mul]
    ring
  rw [h,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm]

theorem xvan (f : ℝ[X]) (h : X^21 ∣ f) (k : Fin 21) : f.coeff k.val=0 := by
  obtain ⟨p,rfl⟩ := h
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro pair hp
  have eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have ne : pair.1≠21 := by have:=k.isLt;omega
  simp [coeff_X_pow,ne,Ne.symm ne]

theorem shifted {p : ℝ[X]} (h : 21 ≤ rootMultiplicity 1 p) :
    X^21 ∣ p.comp (1+X) := by
  obtain ⟨q,hq⟩ := (pow_dvd_pow (X-C (1:ℝ)) h).trans (pow_rootMultiplicity_dvd p 1)
  refine ⟨q.comp (1+X),?_⟩
  rw [hq,mul_comp,pow_comp,sub_comp,X_comp,C_comp]
  simp

noncomputable def prodTerm (c : Fin 4 → ℝ) (d : Fin 4 → Nat) (r : Nat) (i j l : Fin 4) : ℝ[X] :=
  C (c i*c j*c l)*(1+X)^(r+d i+d j+d l)

theorem expand (c : Fin 3 → Fin 4 → ℝ) (d : Fin 3 → Fin 4 → Nat) :
    (body c d).comp (1+X)=∑ r : Fin 3, ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
      prodTerm (c r) (d r) r.val i j l := by
  classical
  simp only [body,arm,sum_comp,mul_comp,pow_comp,X_comp,C_comp]
  apply Finset.sum_congr rfl
  intro r _
  rw [show (∑ i, C (c r i)*(1+X)^d r i)^3 =
      (∑ i, C (c r i)*(1+X)^d r i)*(∑ i, C (c r i)*(1+X)^d r i)*(∑ i, C (c r i)*(1+X)^d r i) by ring]
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  simp [prodTerm,pow_add]
  ring

theorem sumcoeff {I : Type*} (S : Finset I) (f : I → ℝ[X]) (k : Nat) :
    (∑ i ∈ S, f i).coeff k = ∑ i ∈ S, (f i).coeff k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [ha,ih,coeff_add]

theorem integerRows (c : Fin 3 → Fin 4 → ℝ) (d : Fin 3 → Fin 4 → Nat)
    (contact : 21 ≤ rootMultiplicity 1 (body c d)) (k : Fin 21) :
    (∑ r : Fin 3, ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
      c r i*c r j*c r l*(((r.val+d r i+d r j+d r l).choose k.val : Nat) : ℝ))=0 := by
  have h := xvan _ (shifted contact) k
  rw [expand] at h
  simpa only [sumcoeff,prodTerm,coeff_C_mul,binJet] using h
end PEqualNP.Outside.L_gct_238_PhysicalRows
