import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_238.SquareSparse
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

noncomputable def kill (a : ℕ) (p : K[X]) : K[X] := X * derivative p - C (a : K) * p

theorem killCoeff (p : K[X]) (a j : ℕ) :
    (kill a p).coeff j = ((j:K) - (a:K))*p.coeff j := by
  cases j with
  | zero => simp [kill]
  | succ j =>
    simp only [kill,coeff_sub,coeff_X_mul,coeff_derivative,coeff_C_mul]
    push_cast
    ring

theorem step (p : K[X]) (x : K) (a k : ℕ)
    (h : (X-C x)^(k+1) ∣ p) : (X-C x)^k ∣ kill a p := by
  obtain ⟨q,rfl⟩ := h
  refine ⟨X*(C (((k+1:ℕ):K))*q + (X-C x)*derivative q) - C (a:K)*(X-C x)*q,?_⟩
  unfold kill
  rw [derivative_mul,derivative_pow]
  simp only [Nat.add_sub_cancel,derivative_sub,derivative_X,derivative_C,sub_zero,mul_one,pow_succ]
  ring

theorem singletonCase (p : K[X]) (a : ℕ) (hk : kill a p=0) :
    p=C (p.coeff a)*X^a := by
  ext j
  by_cases eq : a=j
  · subst j
    simp [coeff_C_mul_X_pow]
  · have h := killCoeff p a j
    rw [hk,coeff_zero] at h
    have hj : (j : K)≠(a:K) := by exact_mod_cast Ne.symm eq
    have z : p.coeff j=0 := (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr hj)
    simp [coeff_C_mul_X_pow,eq,Ne.symm eq,z]

theorem count (x : K) (hx : x≠0) (k : ℕ) (p : K[X]) (hp : p≠0)
    (multiple : (X-C x)^k ∣ p) : k < p.support.card := by
  classical
  have nonempty (f : K[X]) (hf : f≠0) : f.support.Nonempty := by
    by_contra h
    apply hf
    ext i
    by_contra hi
    exact h ⟨i,Polynomial.mem_support_iff.mpr (by simpa using hi)⟩
  induction k generalizing p with
  | zero => exact Finset.card_pos.mpr (nonempty _ hp)
  | succ k ih =>
    obtain ⟨a,ha⟩ := nonempty _ hp
    have neq : kill a p≠0 := by
      intro z
      have hv : p.eval x=0 := by
        obtain ⟨q,hq⟩ := multiple
        simp [hq]
      have form := singletonCase p a z
      have ev := congrArg (Polynomial.eval x) form
      rw [hv] at ev
      simp only [eval_mul,eval_C,eval_pow,eval_X] at ev
      exact (mul_ne_zero (Polynomial.mem_support_iff.mp ha) (pow_ne_zero _ hx)) ev.symm
    have subset : (kill a p).support ⊆ p.support.erase a := by
      intro j hj
      have hk := Polynomial.mem_support_iff.mp hj
      rw [killCoeff] at hk
      have nz := mul_ne_zero_iff.mp hk
      apply Finset.mem_erase.mpr
      exact ⟨fun e => nz.1 (by rw [e]; exact sub_self _),Polynomial.mem_support_iff.mpr nz.2⟩
    have lt := ih _ neq (step p x a k multiple)
    have small := Finset.card_le_card subset
    have cut := Finset.card_erase_add_one ha
    omega

theorem bound (x : K) (hx : x≠0) (p : K[X]) (hp : p≠0) :
    p.rootMultiplicity x < p.support.card := by
  apply count x hx _ p hp
  exact Polynomial.pow_rootMultiplicity_dvd p x
end PEqualNP.Outside.L_gct_238.SquareSparse


namespace PEqualNP.Outside.L_gct_238.PencilKernel
open Polynomial
set_option maxHeartbeats 0
set_option maxRecDepth 32768
noncomputable section
abbrev P := ℝ[X]
def modes : Finset Nat := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24}
def wt : Nat → Int
  | 0 => 23
  | 1 => -528
  | 2 => 5796
  | 3 => -40480
  | 4 => 201894
  | 5 => -765072
  | 6 => 2288132
  | 7 => -5537664
  | 8 => 11032065
  | 9 => -18305056
  | 10 => 25496328
  | 11 => -29953728
  | 12 => 29745716
  | 13 => -24961440
  | 14 => 17651304
  | 15 => -10460032
  | 16 => 5148297
  | 17 => -2076624
  | 18 => 672980
  | 19 => -170016
  | 20 => 31878
  | 21 => -4048
  | 22 => 276
  | 24 => -1
  | _ => 0
def mk (y : Nat → ℝ) : P := ∑ e ∈ modes, C (y e)*X^e
def U : P := mk fun e => (wt e : ℝ)
def V : P := mk fun e => (wt e : ℝ) * (e : ℝ)
theorem sumcoeff {I : Type*} (S : Finset I) (f : I → ℝ[X]) (k : Nat) :
    (∑ i ∈ S, f i).coeff k = ∑ i ∈ S, (f i).coeff k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [ha,ih,coeff_add]

private theorem mkCoeff (y : Nat → ℝ) (e : Nat) :
    (mk y).coeff e = if e∈modes then y e else 0 := by
  classical
  rw [mk,sumcoeff]
  by_cases he : e∈modes
  · rw [if_pos he,Finset.sum_eq_single e]
    · simp [coeff_C_mul_X_pow]
    · intro j _ hj
      simp [coeff_C_mul_X_pow,hj,Ne.symm hj]
    · exact fun hn => (hn he).elim
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro j hj
    have ne : j≠e := fun eq => he (eq ▸ hj)
    simp [coeff_C_mul_X_pow,ne,Ne.symm ne]
private theorem divU : (X-C (1:ℝ))^22 ∣ U := by
  refine ⟨23 - 22 * X - X^2, ?_⟩
  norm_num [U,mk,modes,wt,Finset.sum_insert] <;> ring
private theorem divV : (X-C (1:ℝ))^22 ∣ V := by
  refine ⟨-(528*X) - 24*X^2, ?_⟩
  norm_num [V,mk,modes,wt,Finset.sum_insert] <;> ring

theorem kernel (y : Nat → ℝ) (high : (X-C (1:ℝ))^22 ∣ mk y) :
    ∃ c d : ℝ, ∀ e ∈ modes, y e=(wt e : ℝ)*(c+d*e) := by
  classical
  let c := y 0 / 23
  let d := (-y 24 - c) / 24
  let F := mk y - C c*U - C d*V
  have co (e : Nat) (he : e∈modes) :
      F.coeff e=y e-c*(wt e : ℝ)-d*((wt e : ℝ)*e) := by
    simp only [F,coeff_sub,coeff_C_mul,U,V,mkCoeff,if_pos he]
  have cz : F.coeff 0=0 := by
    rw [co 0 (by decide)]
    norm_num [wt,c,d] <;> ring
  have cl : F.coeff 24=0 := by
    rw [co 24 (by decide)]
    norm_num [wt,c,d] <;> ring
  have inside : F.support ⊆ (modes.erase 0).erase 24 := by
    intro e he
    have hn := mem_support_iff.mp he
    have hz : e≠0 := by rintro rfl; exact hn cz
    have hl : e≠24 := by rintro rfl; exact hn cl
    apply Finset.mem_erase.mpr
    refine ⟨hl,Finset.mem_erase.mpr ⟨hz,?_⟩⟩
    by_contra absent
    exact hn (by simp [F,coeff_sub,coeff_C_mul,U,V,mkCoeff,absent])
  have zero : F=0 := by
    by_contra nz
    have dv : (X-C (1:ℝ))^22 ∣ F :=
      dvd_sub (dvd_sub high (dvd_mul_of_dvd_right divU _)) (dvd_mul_of_dvd_right divV _)
    have bound := PEqualNP.Outside.L_gct_238.SquareSparse.count (1:ℝ) one_ne_zero 22 F nz dv
    have sm := Finset.card_le_card inside
    have z : ((modes.erase 0).erase 24).card=22 := by decide +kernel
    omega
  refine ⟨c,d,?_⟩
  intro e he
  have eq := co e he
  rw [zero] at eq
  simp only [coeff_zero] at eq
  linarith

theorem at_positive_root (y : Nat → ℝ) (x : ℝ) (hx : 0<x) (nz : mk y≠0)
    (hi : 21<(mk y).rootMultiplicity x) :
    ∃ c d : ℝ, ∀ e∈modes, y e*x^e=(wt e : ℝ)*(c+d*e) := by
  apply kernel (fun e => y e*x^e)
  have divi : (X-C x)^22 ∣ mk y := (le_rootMultiplicity_iff nz).mp (by omega)
  obtain ⟨q,hq⟩ := divi
  have scale : (mk y).comp (C x*X)=mk (fun e => y e*x^e) := by
    simp only [mk,sum_comp,mul_comp,C_comp,pow_comp,X_comp,mul_pow,← C_pow,← C_mul]
    apply Finset.sum_congr rfl
    intro i hi
    simp [map_mul]
    ring
  rw [←scale,hq,mul_comp,pow_comp,sub_comp,X_comp,C_comp]
  refine ⟨(C x)^22*q.comp (C x*X),?_⟩
  have unit : C x*X-C x = (X-C (1:ℝ))*C x := by simp; ring
  rw [unit,mul_pow]
  ring
end
end PEqualNP.Outside.L_gct_238.PencilKernel
