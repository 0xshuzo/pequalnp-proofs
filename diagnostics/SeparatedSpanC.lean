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

namespace Split238
open Polynomial
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section
abbrev P := ℝ[X]

def cubic (a b c d : ℝ) : P := C a + C b * X + C c * X^2 + C d * X^3

def block (a b c d : ℝ) : P :=
  C (a^3)*X^15 + C (3*a^2*b)*X^16 + C (3*a^2*c + 3*a*b^2)*X^17 + C (3*a^2*d + 6*a*b*c + b^3)*X^18 + C (6*a*b*d + 3*a*c^2 + 3*b^2*c)*X^19 + C (6*a*c*d + 3*b^2*d + 3*b*c^2)*X^20 + C (3*a*d^2 + 6*b*c*d + c^3)*X^21 + C (3*b*d^2 + 3*c^2*d)*X^22 + C (3*c*d^2)*X^23 + C (d^3)*X^24

private theorem block_eq (a b c d : ℝ) : (X:P)^15 * cubic a b c d ^ 3 = block a b c d := by
  simp only [cubic,block,map_add,map_mul,map_pow,map_ofNat]
  ring

def basis (x : ℝ) : P := (X-C x)^22 * (55*X^2 + 130*C x*X + 91*C x^2)

def expanded (x : ℝ) : P :=
  C ((91:ℝ)*x^24)*X^0 + C ((-1872:ℝ)*x^23)*X^1 + C ((18216:ℝ)*x^22)*X^2 + C ((-111320:ℝ)*x^21)*X^3 + C ((478170:ℝ)*x^20)*X^4 + C ((-1530144:ℝ)*x^19)*X^5 + C ((3768688:ℝ)*x^18)*X^6 + C ((-7268184:ℝ)*x^17)*X^7 + C ((11032065:ℝ)*x^16)*X^8 + C ((-13075040:ℝ)*x^15)*X^9 + C ((11767536:ℝ)*x^14)*X^10 + C ((-7488432:ℝ)*x^13)*X^11 + C ((2704156:ℝ)*x^12)*X^12 + C ((-1307504:ℝ)*x^9)*X^15 + C ((2206413:ℝ)*x^8)*X^16 + C ((-2076624:ℝ)*x^7)*X^17 + C ((1345960:ℝ)*x^6)*X^18 + C ((-637560:ℝ)*x^5)*X^19 + C ((223146:ℝ)*x^4)*X^20 + C ((-56672:ℝ)*x^3)*X^21 + C ((9936:ℝ)*x^2)*X^22 + C ((-1080:ℝ)*x^1)*X^23 + C ((55:ℝ)*x^0)*X^24

private theorem basis_eq (x : ℝ) : basis x = expanded x := by
  simp only [basis,expanded,map_mul,map_pow,map_neg,map_ofNat]
  ring

def domain : Finset ℕ := (Finset.range 13) ∪ (Finset.Icc 15 23)

private theorem unique (x t : ℝ) (hx : x ≠ 0) (p : P)
    (common : (X-C x)^22 ∣ p) (sub : (p-C t*basis x).support ⊆ domain) :
    p = C t*basis x := by
  have d2 : (X-C x)^22 ∣ C t*basis x := ⟨C t*(55*X^2+130*C x*X+91*C x^2),by unfold basis;ring⟩
  by_contra ne
  have nzero := sub_ne_zero.mpr ne
  have h := Sparse238.count x hx 22 (p-C t*basis x) nzero (dvd_sub common d2)
  have cap := Finset.card_le_card sub
  have size : domain.card=22 := by decide +kernel
  omega

private theorem leading (a b c d t x : ℝ) (nz : d ≠ 0) (hx : x ≠ 0)
    (h0 : d^3=55*t) (h1 : 3*c*d^2 = -1080*t*x)
    (h2 : 3*b*d^2+3*c^2*d=9936*t*x^2)
    (h3 : 3*a*d^2+6*b*c*d+c^3= -56672*t*x^3)
    (h4 : 6*a*c*d+3*b^2*d+3*b*c^2=223146*t*x^4) : False := by
  have cn : c= -(72/11)*d*x := by
    apply (mul_left_cancel₀ (pow_ne_zero 2 nz))
    linear_combination h1/3 + 72*x*h0/11
  have bn : b= (10512/605)*d*x^2 := by
    rw [cn] at h2
    apply (mul_left_cancel₀ (pow_ne_zero 2 nz))
    linear_combination h2/3 - 3312*x^2*h0/55
  have an : a= -(449888/19965)*d*x^3 := by
    rw [cn,bn] at h3
    apply (mul_left_cancel₀ (pow_ne_zero 2 nz))
    linear_combination h3/3 + 56672*x^3*h0/165
  rw [cn,bn,an] at h4
  have contra : (d^3)*(x^4)=0 := by
    linear_combination (-366025/12197718)*h4 + (366025/12197718)*(223146/55)*x^4*h0
  exact (mul_ne_zero (pow_ne_zero 3 nz) (pow_ne_zero 4 hx)) contra

/-- The lower polynomial is arbitrary through degree twelve; the high arm is a shifted cubic cubed. -/
theorem separated (L : P) (a b c d x : ℝ) (low : L.natDegree ≤ 12) (hx : 0 < x)
    (nz : L+X^15*cubic a b c d^3 ≠ 0) :
    (L+X^15*cubic a b c d^3).rootMultiplicity x ≤ 21 := by
  rw [block_eq] at nz ⊢
  by_contra! hi
  have dv : (X-C x)^22 ∣ L+block a b c d := (le_rootMultiplicity_iff nz).mp hi
  let t : ℝ := d^3/55
  have eq0 : d^3=55*t := by dsimp [t];ring
  have band : (L+block a b c d-C t*basis x).support ⊆ domain := by
    intro j h
    by_contra skip
    have cut : ¬(j<13 ∨ (15≤j ∧ j≤23)) := by simpa [domain] using skip
    have high : 12<j := by omega
    have zero := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt low high)
    have val := mem_support_iff.mp h
    rw [basis_eq,coeff_sub,coeff_add,zero,zero_add,coeff_C_mul] at val
    by_cases edge : j=24
    · subst j
      simp only [block,expanded,coeff_add,coeff_C_mul_X_pow] at val
      norm_num at val
      exact val (by linarith)
    · have off : ∀ idx : ℕ, (idx ≤ 12 ∨ (15 ≤ idx ∧ idx ≤ 24)) → j ≠ idx := by intro idx hidx; omega
      simp only [block,expanded,coeff_add,coeff_C_mul_X_pow] at val
      have skip0 : j ≠ 0 := off 0 (by omega)
      have skip1 : j ≠ 1 := off 1 (by omega)
      have skip2 : j ≠ 2 := off 2 (by omega)
      have skip3 : j ≠ 3 := off 3 (by omega)
      have skip4 : j ≠ 4 := off 4 (by omega)
      have skip5 : j ≠ 5 := off 5 (by omega)
      have skip6 : j ≠ 6 := off 6 (by omega)
      have skip7 : j ≠ 7 := off 7 (by omega)
      have skip8 : j ≠ 8 := off 8 (by omega)
      have skip9 : j ≠ 9 := off 9 (by omega)
      have skip10 : j ≠ 10 := off 10 (by omega)
      have skip11 : j ≠ 11 := off 11 (by omega)
      have skip12 : j ≠ 12 := off 12 (by omega)
      have skip15 : j ≠ 15 := off 15 (by omega)
      have skip16 : j ≠ 16 := off 16 (by omega)
      have skip17 : j ≠ 17 := off 17 (by omega)
      have skip18 : j ≠ 18 := off 18 (by omega)
      have skip19 : j ≠ 19 := off 19 (by omega)
      have skip20 : j ≠ 20 := off 20 (by omega)
      have skip21 : j ≠ 21 := off 21 (by omega)
      have skip22 : j ≠ 22 := off 22 (by omega)
      have skip23 : j ≠ 23 := off 23 (by omega)
      have skip24 : j ≠ 24 := off 24 (by omega)
      simp [skip0, skip1, skip2, skip3, skip4, skip5, skip6, skip7, skip8, skip9, skip10, skip11, skip12, skip15, skip16, skip17, skip18, skip19, skip20, skip21, skip22, skip23, skip24] at val
  have same := unique x t hx.ne' (L+block a b c d) dv band
  have nzD : d ≠ 0 := by
    intro z; have tz : t=0 := by simp [t,z]
    rw [tz] at same
    exact nz (by simpa using same)
  apply leading a b c d t x nzD hx.ne' eq0
  · have eq := congrArg (fun z : P => z.coeff 23) same
    have lo : L.coeff 23=0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [basis_eq] at eq
    simp only [coeff_C_mul] at eq
    simp only [block,expanded,coeff_add,coeff_C_mul_X_pow,lo] at eq
    norm_num at eq
    linarith only [eq]
  · have eq := congrArg (fun z : P => z.coeff 22) same
    have lo : L.coeff 22=0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [basis_eq] at eq
    simp only [coeff_C_mul] at eq
    simp only [block,expanded,coeff_add,coeff_C_mul_X_pow,lo] at eq
    norm_num at eq
    linarith only [eq]
  · have eq := congrArg (fun z : P => z.coeff 21) same
    have lo : L.coeff 21=0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [basis_eq] at eq
    simp only [coeff_C_mul] at eq
    simp only [block,expanded,coeff_add,coeff_C_mul_X_pow,lo] at eq
    norm_num at eq
    linarith only [eq]
  · have eq := congrArg (fun z : P => z.coeff 20) same
    have lo : L.coeff 20=0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [basis_eq] at eq
    simp only [coeff_C_mul] at eq
    simp only [block,expanded,coeff_add,coeff_C_mul_X_pow,lo] at eq
    norm_num at eq
    linarith only [eq]

end
end Split238
