import PEqualNP.Defs
namespace Sparse238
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
end Sparse238



namespace PEqualNP.Outside.L_gct_236.SpanSeven
open Polynomial
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
noncomputable section
abbrev P := ℝ[X]
def left (a b c : ℝ) : P := C a*X^0+C b*X^2+C c*X^3
def middle (a b c : ℝ) : P := C a*X^0+C b*X^2+C c*X^7
def right (a b c : ℝ) : P := C a*X^0+C b*X^3+C c*X^7
def raw (a b c d e f g h i : ℝ) : P := C (1*a*a*a+1*d*d*d+1*g*g*g)*X^0+C (3*a*a*b+3*d*d*e)*X^2+C (3*a*a*c+3*g*g*h)*X^3+C (3*a*b*b+3*d*e*e)*X^4+C (6*a*b*c)*X^5+C (3*a*c*c+1*b*b*b+1*e*e*e+3*g*h*h)*X^6+C (3*b*b*c+3*d*d*f+3*g*g*i)*X^7+C (3*b*c*c)*X^8+C (1*c*c*c+6*d*e*f+1*h*h*h)*X^9+C (6*g*h*i)*X^10+C (3*e*e*f)*X^11+C (3*h*h*i)*X^13+C (3*d*f*f+3*g*i*i)*X^14+C (3*e*f*f)*X^16+C (3*h*i*i)*X^17+C (1*f*f*f+1*i*i*i)*X^21
private theorem expansion (a b c d e f g h i : ℝ) : left a b c ^ 3 + middle d e f ^ 3 + right g h i ^ 3=raw a b c d e f g h i := by
  simp only [raw,left,middle,right,map_add,map_mul,map_one,map_ofNat]
  ring
def basis (u : ℝ) : P := C (-570*u^21)*X^0+C (61880*u^19)*X^2+C (-542640*u^18)*X^3+C (2457840*u^17)*X^4+C (-7201285*u^16)*X^5+C (14814072*u^15)*X^6+C (-22170720*u^14)*X^7+C (24373580*u^13)*X^8+C (-19399380*u^12)*X^9+C (10581480*u^11)*X^10+C (-3292016*u^10)*X^11+C (474810*u^8)*X^13+C (-167960*u^7)*X^14+C (13566*u^5)*X^16+C (-2660*u^4)*X^17+C (3*u^0)*X^21
private theorem basis_dvd (u : ℝ) : (X-C u)^15 ∣ basis u := by
  refine ⟨C (570*u^6)*X^0+C (8550*u^5)*X^1+C (6520*u^4)*X^2+C (2040*u^3)*X^3+C (360*u^2)*X^4+C (45*u^1)*X^5+C (3*u^0)*X^6, ?_⟩
  simp only [basis,map_mul,map_pow,map_neg,map_one,map_ofNat]
  ring
def band : Finset ℕ := {0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17}
theorem bound (a b c d e f g h i u : ℝ) (hu : 0 < u) (nz : left a b c ^ 3 + middle d e f ^ 3 + right g h i ^ 3 ≠ 0) :
    (left a b c ^ 3 + middle d e f ^ 3 + right g h i ^ 3).rootMultiplicity u ≤ 14 := by
  rw [expansion] at nz ⊢
  by_contra! hi
  have divi := (le_rootMultiplicity_iff nz).mp hi
  let t : ℝ := 1*f*f*f+1*i*i*i
  have supp : (raw a b c d e f g h i-C (t/3)*basis u).support ⊆ band := by
    intro n hn
    by_contra off
    have val := mem_support_iff.mp hn
    rw [coeff_sub,coeff_C_mul] at val
    simp only [raw,basis,coeff_add,coeff_C_mul_X_pow] at val
    by_cases edge : n = 21
    · subst n
      norm_num [t] at val <;> ring_nf at val
    · have hnot : ∀ i ∈ band, n ≠ i := by
        intro v hv eq
        exact off (eq.symm ▸ hv)
      have n0 : n ≠ 0 := hnot 0 (by decide +kernel)
      have n2 : n ≠ 2 := hnot 2 (by decide +kernel)
      have n3 : n ≠ 3 := hnot 3 (by decide +kernel)
      have n4 : n ≠ 4 := hnot 4 (by decide +kernel)
      have n5 : n ≠ 5 := hnot 5 (by decide +kernel)
      have n6 : n ≠ 6 := hnot 6 (by decide +kernel)
      have n7 : n ≠ 7 := hnot 7 (by decide +kernel)
      have n8 : n ≠ 8 := hnot 8 (by decide +kernel)
      have n9 : n ≠ 9 := hnot 9 (by decide +kernel)
      have n10 : n ≠ 10 := hnot 10 (by decide +kernel)
      have n11 : n ≠ 11 := hnot 11 (by decide +kernel)
      have n13 : n ≠ 13 := hnot 13 (by decide +kernel)
      have n14 : n ≠ 14 := hnot 14 (by decide +kernel)
      have n16 : n ≠ 16 := hnot 16 (by decide +kernel)
      have n17 : n ≠ 17 := hnot 17 (by decide +kernel)
      simp [edge,n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n13, n14, n16, n17] at val
  have d2 : (X-C u)^15 ∣ C (t/3)*basis u := dvd_mul_of_dvd_right (basis_dvd u) _
  have same : raw a b c d e f g h i = C (t/3)*basis u := by
    by_contra ne
    have len := Sparse238.count u (ne_of_gt hu) 15 _ (sub_ne_zero.mpr ne) (dvd_sub divi d2)
    have cap := Finset.card_le_card supp
    have sz : band.card=15 := by decide +kernel
    omega
  have tn : t≠0 := by
    intro z
    apply nz
    simpa [z] using same
  have h21 : 1*f*f*f+1*i*i*i = (t/3)*(3*u^0) := by
    have eq := congrArg (fun z : P => z.coeff 21) same
    simp only [coeff_C_mul] at eq
    simp only [raw,basis,coeff_add,coeff_C_mul_X_pow] at eq
    norm_num at eq ⊢ <;> linarith only [eq]
  have h16 : 3*e*f*f = (t/3)*(13566*u^5) := by
    have eq := congrArg (fun z : P => z.coeff 16) same
    simp only [coeff_C_mul] at eq
    simp only [raw,basis,coeff_add,coeff_C_mul_X_pow] at eq
    norm_num at eq ⊢ <;> linarith only [eq]
  have h11 : 3*e*e*f = (t/3)*(-3292016*u^10) := by
    have eq := congrArg (fun z : P => z.coeff 11) same
    simp only [coeff_C_mul] at eq
    simp only [raw,basis,coeff_add,coeff_C_mul_X_pow] at eq
    norm_num at eq ⊢ <;> linarith only [eq]
  have h17 : 3*h*i*i = (t/3)*(-2660*u^4) := by
    have eq := congrArg (fun z : P => z.coeff 17) same
    simp only [coeff_C_mul] at eq
    simp only [raw,basis,coeff_add,coeff_C_mul_X_pow] at eq
    norm_num at eq ⊢ <;> linarith only [eq]
  have h13 : 3*h*h*i = (t/3)*(474810*u^8) := by
    have eq := congrArg (fun z : P => z.coeff 13) same
    simp only [coeff_C_mul] at eq
    simp only [raw,basis,coeff_add,coeff_C_mul_X_pow] at eq
    norm_num at eq ⊢ <;> linarith only [eq]
  have pressure : 3*(3*e*e*f)*(3*h*h*i)*(1*f*f*f+1*i*i*i) = (3*e*f*f)^2*(3*h*h*i)+(3*h*i*i)^2*(3*e*e*f) := by ring
  rw [h11,h13,h21,h16,h17] at pressure
  ring_nf at pressure
  have product : t^3*u^18=0 := by nlinarith only [pressure]
  exact (mul_ne_zero (pow_ne_zero 3 tn) (pow_ne_zero 18 (ne_of_gt hu))) product
end
end PEqualNP.Outside.L_gct_236.SpanSeven
