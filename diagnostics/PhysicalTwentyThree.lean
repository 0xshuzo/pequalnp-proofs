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


namespace PEqualNP.Outside.L_gct_239_aux.Polar

def minor (a b c d e f g h i : ℝ) : ℝ :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

theorem twoRows (a b c d e f u v w x y z : ℝ) :
    minor (a*u+d*x) (a*v+d*y) (a*w+d*z)
      (b*u+e*x) (b*v+e*y) (b*w+e*z)
      (c*u+f*x) (c*v+f*y) (c*w+f*z) = 0 := by
  unfold minor
  ring

def tensor {ι : Type*} (p q : ι → ℝ) (i j k : ι) : ℝ :=
  p i * p j * p k + q i * q j * q k

theorem repeatedCube {ι : Type*} (p q : ι → ℝ) (r s t a b c d e f : ι) :
    minor (tensor p q r a b) (tensor p q r c d) (tensor p q r e f)
      (tensor p q s a b) (tensor p q s c d) (tensor p q s e f)
      (tensor p q t a b) (tensor p q t c d) (tensor p q t e f) = 0 := by
  simpa only [tensor, mul_assoc] using
    twoRows (p r) (p s) (p t) (q r) (q s) (q t)
      (p a*p b) (p c*p d) (p e*p f) (q a*q b) (q c*q d) (q e*q f)

end PEqualNP.Outside.L_gct_239_aux.Polar

namespace PEqualNP.Outside.L_gct_239_aux.Physical
open Polynomial
open PEqualNP.Outside.L_gct_239_aux.Polar
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section
abbrev P := ℝ[X]
def single (a b c d : ℝ) : P := C a*X^0+C b*X^1+C c*X^5+C d*X^7
def twice (a b c d : ℝ) : P := C a*X^0+C b*X^3+C c*X^7+C d*X^8
def raw (a b c d e f g h i j k l : ℝ) : P :=
  C (1*a*a*a+1*e*e*e+1*i*i*i)*X^0 + C (3*a*a*b)*X^1 + C (3*a*b*b)*X^2 + C (1*b*b*b+3*e*e*f+3*i*i*j)*X^3 + C (3*a*a*c)*X^5 + C (6*a*b*c+3*e*f*f+3*i*j*j)*X^6 + C (3*a*a*d+3*b*b*c+3*e*e*g+3*i*i*k)*X^7 + C (6*a*b*d+3*e*e*h+3*i*i*l)*X^8 + C (3*b*b*d+1*f*f*f+1*j*j*j)*X^9 + C (3*a*c*c+6*e*f*g+6*i*j*k)*X^10 + C (3*b*c*c+6*e*f*h+6*i*j*l)*X^11 + C (6*a*c*d)*X^12 + C (6*b*c*d+3*f*f*g+3*j*j*k)*X^13 + C (3*a*d*d+3*e*g*g+3*f*f*h+3*i*k*k+3*j*j*l)*X^14 + C (3*b*d*d+1*c*c*c+6*e*g*h+6*i*k*l)*X^15 + C (3*e*h*h+3*i*l*l)*X^16 + C (3*c*c*d+3*f*g*g+3*j*k*k)*X^17 + C (6*f*g*h+6*j*k*l)*X^18 + C (3*c*d*d+3*f*h*h+3*j*l*l)*X^19 + C (1*d*d*d+1*g*g*g+1*k*k*k)*X^21 + C (3*g*g*h+3*k*k*l)*X^22 + C (3*g*h*h+3*k*l*l)*X^23 + C (1*h*h*h+1*l*l*l)*X^24
private theorem expansion (a b c d e f g h i j k l : ℝ) : single a b c d ^ 3 + twice e f g h ^ 3 + twice i j k l ^ 3 = raw a b c d e f g h i j k l := by
  simp only [single,twice,raw,map_add,map_mul,map_pow,map_ofNat]
  ring
def basis : P := C (1)*X^0 + C ((-171/10:ℝ))*X^1 + C ((621/5:ℝ))*X^2 + C ((-4301/10:ℝ))*X^3 + C ((15939/2:ℝ))*X^5 + C ((-235543/5:ℝ))*X^6 + C ((1687257/10:ℝ))*X^7 + C ((-2206413/5:ℝ))*X^8 + C (898909)*X^9 + C (-1470942)*X^10 + C ((9828567/5:ℝ))*X^11 + C ((-10816624/5:ℝ))*X^12 + C ((9828567/5:ℝ))*X^13 + C (-1470942)*X^14 + C (898909)*X^15 + C ((-2206413/5:ℝ))*X^16 + C ((1687257/10:ℝ))*X^17 + C ((-235543/5:ℝ))*X^18 + C ((15939/2:ℝ))*X^19 + C ((-4301/10:ℝ))*X^21 + C ((621/5:ℝ))*X^22 + C ((-171/10:ℝ))*X^23 + C (1)*X^24
private theorem basis_dvd : (X-C (1:ℝ))^22 ∣ basis := by
  refine ⟨C (1)*X^0+C ((49/10:ℝ))*X^1+C (1)*X^2, ?_⟩
  simp only [basis,map_div₀,map_neg,map_ofNat,map_one]
  ring
def band : Finset ℕ := {0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23}
private theorem identify (a b c d e f g h i j k l : ℝ) (nz : raw a b c d e f g h i j k l ≠ 0)
    (divi : (X-C (1:ℝ))^22 ∣ raw a b c d e f g h i j k l) :
    ∃ t : ℝ, t ≠ 0 ∧ raw a b c d e f g h i j k l = C t*basis := by
  let t : ℝ := 1*h*h*h+1*l*l*l
  have supportBound : (raw a b c d e f g h i j k l-C t*basis).support ⊆ band := by
    intro n hn
    by_contra off
    have val := mem_support_iff.mp hn
    rw [coeff_sub,coeff_C_mul] at val
    simp only [raw,basis,coeff_add,coeff_C_mul_X_pow] at val
    by_cases edge : n = 24
    · subst n
      simp [t] at val
    · have hnot : ∀ i ∈ band, n ≠ i := by
        intro v hv eq
        exact off (eq.symm ▸ hv)
      have absent0 : n ≠ 0 := hnot 0 (by decide +kernel)
      have absent1 : n ≠ 1 := hnot 1 (by decide +kernel)
      have absent2 : n ≠ 2 := hnot 2 (by decide +kernel)
      have absent3 : n ≠ 3 := hnot 3 (by decide +kernel)
      have absent5 : n ≠ 5 := hnot 5 (by decide +kernel)
      have absent6 : n ≠ 6 := hnot 6 (by decide +kernel)
      have absent7 : n ≠ 7 := hnot 7 (by decide +kernel)
      have absent8 : n ≠ 8 := hnot 8 (by decide +kernel)
      have absent9 : n ≠ 9 := hnot 9 (by decide +kernel)
      have absent10 : n ≠ 10 := hnot 10 (by decide +kernel)
      have absent11 : n ≠ 11 := hnot 11 (by decide +kernel)
      have absent12 : n ≠ 12 := hnot 12 (by decide +kernel)
      have absent13 : n ≠ 13 := hnot 13 (by decide +kernel)
      have absent14 : n ≠ 14 := hnot 14 (by decide +kernel)
      have absent15 : n ≠ 15 := hnot 15 (by decide +kernel)
      have absent16 : n ≠ 16 := hnot 16 (by decide +kernel)
      have absent17 : n ≠ 17 := hnot 17 (by decide +kernel)
      have absent18 : n ≠ 18 := hnot 18 (by decide +kernel)
      have absent19 : n ≠ 19 := hnot 19 (by decide +kernel)
      have absent21 : n ≠ 21 := hnot 21 (by decide +kernel)
      have absent22 : n ≠ 22 := hnot 22 (by decide +kernel)
      have absent23 : n ≠ 23 := hnot 23 (by decide +kernel)
      simp [edge,absent0, absent1, absent2, absent3, absent5, absent6, absent7, absent8, absent9, absent10, absent11, absent12, absent13, absent14, absent15, absent16, absent17, absent18, absent19, absent21, absent22, absent23] at val
  have d2 : (X-C (1:ℝ))^22 ∣ C t*basis := dvd_mul_of_dvd_right basis_dvd _
  have same : raw a b c d e f g h i j k l = C t*basis := by
    by_contra ne
    have len := Sparse238.count (1:ℝ) one_ne_zero 22 _ (sub_ne_zero.mpr ne) (dvd_sub divi d2)
    have cap := Finset.card_le_card supportBound
    have size : band.card = 22 := by decide +kernel
    omega
  refine ⟨t, fun z => nz ?_, same⟩
  simpa [z] using same
theorem bound (a b c d e f g h i j k l : ℝ)
    (nz : single a b c d ^ 3 + twice e f g h ^ 3 + twice i j k l ^ 3 ≠ 0) :
    (single a b c d ^ 3 + twice e f g h ^ 3 + twice i j k l ^ 3).rootMultiplicity 1 ≤ 21 := by
  rw [expansion] at nz ⊢
  by_contra! hi
  obtain ⟨t,tn,same⟩ := identify a b c d e f g h i j k l nz ((le_rootMultiplicity_iff nz).mp hi)
  have h1 : 3*a*a*b = (-171/10:ℝ)*t := by
    have eq := congrArg (fun z : P => z.coeff 1) same
    simp only [coeff_C_mul] at eq
    simp only [raw,basis,coeff_add,coeff_C_mul_X_pow] at eq
    norm_num at eq ⊢ <;> linarith only [eq]
  have h2 : 3*a*b*b = (621/5:ℝ)*t := by
    have eq := congrArg (fun z : P => z.coeff 2) same
    simp only [coeff_C_mul] at eq
    simp only [raw,basis,coeff_add,coeff_C_mul_X_pow] at eq
    norm_num at eq ⊢ <;> linarith only [eq]
  have h5 : 3*a*a*c = (15939/2:ℝ)*t := by
    have eq := congrArg (fun z : P => z.coeff 5) same
    simp only [coeff_C_mul] at eq
    simp only [raw,basis,coeff_add,coeff_C_mul_X_pow] at eq
    norm_num at eq ⊢ <;> linarith only [eq]
  have h12 : 6*a*c*d = (-10816624/5:ℝ)*t := by
    have eq := congrArg (fun z : P => z.coeff 12) same
    simp only [coeff_C_mul] at eq
    simp only [raw,basis,coeff_add,coeff_C_mul_X_pow] at eq
    norm_num at eq ⊢ <;> linarith only [eq]
  have h17 : 3*c*c*d+3*f*g*g+3*j*k*k = (1687257/10:ℝ)*t := by
    have eq := congrArg (fun z : P => z.coeff 17) same
    simp only [coeff_C_mul] at eq
    simp only [raw,basis,coeff_add,coeff_C_mul_X_pow] at eq
    norm_num at eq ⊢ <;> linarith only [eq]
  have h18 : 6*f*g*h+6*j*k*l = (-235543/5:ℝ)*t := by
    have eq := congrArg (fun z : P => z.coeff 18) same
    simp only [coeff_C_mul] at eq
    simp only [raw,basis,coeff_add,coeff_C_mul_X_pow] at eq
    norm_num at eq ⊢ <;> linarith only [eq]
  have h19 : 3*c*d*d+3*f*h*h+3*j*l*l = (15939/2:ℝ)*t := by
    have eq := congrArg (fun z : P => z.coeff 19) same
    simp only [coeff_C_mul] at eq
    simp only [raw,basis,coeff_add,coeff_C_mul_X_pow] at eq
    norm_num at eq ⊢ <;> linarith only [eq]
  have h21 : 1*d*d*d+1*g*g*g+1*k*k*k = (-4301/10:ℝ)*t := by
    have eq := congrArg (fun z : P => z.coeff 21) same
    simp only [coeff_C_mul] at eq
    simp only [raw,basis,coeff_add,coeff_C_mul_X_pow] at eq
    norm_num at eq ⊢ <;> linarith only [eq]
  have h22 : 3*g*g*h+3*k*k*l = (621/5:ℝ)*t := by
    have eq := congrArg (fun z : P => z.coeff 22) same
    simp only [coeff_C_mul] at eq
    simp only [raw,basis,coeff_add,coeff_C_mul_X_pow] at eq
    norm_num at eq ⊢ <;> linarith only [eq]
  have h23 : 3*g*h*h+3*k*l*l = (-171/10:ℝ)*t := by
    have eq := congrArg (fun z : P => z.coeff 23) same
    simp only [coeff_C_mul] at eq
    simp only [raw,basis,coeff_add,coeff_C_mul_X_pow] at eq
    norm_num at eq ⊢ <;> linarith only [eq]
  have h24 : 1*h*h*h+1*l*l*l = 1*t := by
    have eq := congrArg (fun z : P => z.coeff 24) same
    simp only [coeff_C_mul] at eq
    simp only [raw,basis,coeff_add,coeff_C_mul_X_pow] at eq
    norm_num at eq ⊢ <;> linarith only [eq]
  have az : a ≠ 0 := by
    intro z; rw [z] at h1; apply tn; linarith only [h1]
  have bz : b ≠ 0 := by
    intro z; rw [z] at h1; apply tn; linarith only [h1]
  have hb : b = (-138/19:ℝ)*a := by
    apply mul_left_cancel₀ (mul_ne_zero az bz)
    linear_combination h2/3 - (-138/19:ℝ)*h1/3
  have ht : t = (460/361:ℝ)*a^3 := by
    rw [hb] at h1
    linear_combination -h1/(-171/10:ℝ)
  have hc : c = (1221990/361:ℝ)*a := by
    rw [ht] at h5
    apply mul_left_cancel₀ (pow_ne_zero 2 az)
    linear_combination h5/3
  have hd : d = (-67184/495:ℝ)*a := by
    rw [ht,hc] at h12
    apply mul_left_cancel₀ (pow_ne_zero 2 az)
    linear_combination h12/(7331940/361:ℝ)
  have v17 : f*g*g+j*k*k = (10667493179486/6859:ℝ)*a^3 := by
    simp only [ht,hb,hc,hd] at h17
    linear_combination h17/3
  have v18 : f*g*h+j*k*l = (-570262/57:ℝ)*a^3 := by
    simp only [ht,hb,hc,hd] at h18
    linear_combination h18/6
  have v19 : f*h*h+j*l*l = (-33426572418386/536085:ℝ)*a^3 := by
    simp only [ht,hb,hc,hd] at h19
    linear_combination h19/3
  have v21 : g*g*g+k*k*k = (109448437660072694/43784742375:ℝ)*a^3 := by
    simp only [ht,hb,hc,hd] at h21
    linear_combination h21/1
  have v22 : g*g*h+k*k*l = (19044/361:ℝ)*a^3 := by
    simp only [ht,hb,hc,hd] at h22
    linear_combination h22/3
  have v23 : g*h*h+k*l*l = (-138/19:ℝ)*a^3 := by
    simp only [ht,hb,hc,hd] at h23
    linear_combination h23/3
  have v24 : h*h*h+l*l*l = (460/361:ℝ)*a^3 := by
    simp only [ht,hb,hc,hd] at h24
    linear_combination h24/1
  have zero := twoRows f g h j k l (g*g) (g*h) (h*h) (k*k) (k*l) (l*l)
  have m122 : f*(g*g)+j*(k*k) = (10667493179486/6859:ℝ)*a^3 := by linear_combination v17
  have m123 : f*(g*h)+j*(k*l) = (-570262/57:ℝ)*a^3 := by linear_combination v18
  have m133 : f*(h*h)+j*(l*l) = (-33426572418386/536085:ℝ)*a^3 := by linear_combination v19
  have m222 : g*(g*g)+k*(k*k) = (109448437660072694/43784742375:ℝ)*a^3 := by linear_combination v21
  have m223 : g*(g*h)+k*(k*l) = (19044/361:ℝ)*a^3 := by linear_combination v22
  have m233 : g*(h*h)+k*(l*l) = (-138/19:ℝ)*a^3 := by linear_combination v23
  have m322 : h*(g*g)+l*(k*k) = (19044/361:ℝ)*a^3 := by linear_combination v22
  have m323 : h*(g*h)+l*(k*l) = (-138/19:ℝ)*a^3 := by linear_combination v23
  have m333 : h*(h*h)+l*(l*l) = (460/361:ℝ)*a^3 := by linear_combination v24
  rw [m122, m123, m133, m222, m223, m233, m322, m323, m333] at zero
  unfold minor at zero
  ring_nf at zero
  exact (pow_ne_zero 9 az) (by nlinarith only [zero])
end
end PEqualNP.Outside.L_gct_239_aux.Physical
