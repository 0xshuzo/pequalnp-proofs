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

namespace PEqualNP.Outside.L_gct_238.TwoDirections
open Polynomial
abbrev P := ℝ[X]

theorem cubeOrder (a : P) (an : a≠0) (x : ℝ) :
    rootMultiplicity x (a^3)=3*rootMultiplicity x a := by
  have e : a^3=(a*a)*a := by ring
  rw [e,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero an an) an),rootMultiplicity_mul (mul_ne_zero an an)]
  omega

set_option maxHeartbeats 1500000 in
theorem ordered (f g : P) (x : ℝ) (hx : x≠0) (ff : f≠0) (gg : g≠0)
    (ord : rootMultiplicity x f ≤ rootMultiplicity x g)
    (fs : f.support.card≤4) (gs : g.support.card≤4) (nz : f^3+g^3≠0) :
    rootMultiplicity x (f^3+g^3)≤13 := by
  classical
  let m := rootMultiplicity x f
  let U := (X-C x)^m
  have un : U≠0 := pow_ne_zero m (X_sub_C_ne_zero x)
  obtain ⟨p,hp,hpr⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd ff x
  change f=U*p at hp
  have px : p.eval x ≠ 0 := fun h => hpr (dvd_iff_isRoot.mpr h)
  obtain ⟨q,hq⟩ := (le_rootMultiplicity_iff gg).mp ord
  change g=U*q at hq
  let L := p^2-p*q+q^2
  have lpos : 0 < L.eval x := by
    simp only [L,eval_add,eval_sub,eval_pow,eval_mul]
    nlinarith only [sq_nonneg (p.eval x-2*q.eval x),sq_pos_of_ne_zero px]
  have ln : L≠0 := fun z => lpos.ne' (by simp [z])
  have fac : f^3+g^3=(f+g)*(U*U*L) := by rw [hp,hq]; dsimp [L];ring
  have nn : (f+g)*(U*U*L)≠0 := fac ▸ nz
  have nfg : f+g≠0 := left_ne_zero_of_mul nn
  have sub : (f+g).support ⊆ f.support ∪ g.support := by
    intro j h
    by_contra v
    have nf : f.coeff j=0 := by by_contra z; exact v (Finset.mem_union_left _ (Polynomial.mem_support_iff.mpr z))
    have ng : g.coeff j=0 := by by_contra z; exact v (Finset.mem_union_right _ (Polynomial.mem_support_iff.mpr z))
    exact (Polynomial.mem_support_iff.mp h) (by simp [coeff_add,nf,ng])
  have small := Sparse238.bound x hx f ff
  have cap := (Finset.card_le_card sub).trans (Finset.card_union_le f.support g.support)
  have dg := Sparse238.bound x hx (f+g) nfg
  have um : rootMultiplicity x U=m := by
    have nz' : U*p≠0 := hp ▸ ff
    change rootMultiplicity x U=rootMultiplicity x f
    rw [hp,rootMultiplicity_mul nz',rootMultiplicity_eq_zero px,Nat.add_zero]
  rw [fac,rootMultiplicity_mul nn,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero un un) ln),
    rootMultiplicity_mul (mul_ne_zero un un),rootMultiplicity_eq_zero lpos.ne',um]
  change m < _ at small
  omega

theorem two (f g : P) (x : ℝ) (hx : x≠0) (fs : f.support.card≤4)
    (gs : g.support.card≤4) (nz : f^3+g^3≠0) : rootMultiplicity x (f^3+g^3)≤13 := by
  by_cases ff : f=0
  · subst f
    simp only [zero_pow (by decide : 3 ≠ 0),zero_add] at nz ⊢
    have gn : g≠0 := by intro h; simp [h] at nz
    rw [cubeOrder _ gn]
    have h := Sparse238.bound x hx g gn
    omega
  by_cases gg : g=0
  · subst g
    simp only [zero_pow (by decide : 3 ≠ 0),add_zero] at nz ⊢
    rw [cubeOrder _ ff]
    have h := Sparse238.bound x hx f ff
    omega
  rcases le_total (rootMultiplicity x f) (rootMultiplicity x g) with h|h
  · exact ordered f g x hx ff gg h fs gs nz
  · rw [add_comm] at nz ⊢
    exact ordered g f x hx gg ff h gs fs nz

end PEqualNP.Outside.L_gct_238.TwoDirections
