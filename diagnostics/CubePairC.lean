import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_239.MirrorSparse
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
end PEqualNP.Outside.L_gct_239.MirrorSparse

namespace PEqualNP.Outside.L_gct_239.Mirror
open Polynomial
abbrev Poly := ℝ[X]
theorem subcap (p q : Poly) : (p-q).support.card≤p.support.card+q.support.card := by
  classical
  have sub : (p-q).support⊆p.support∪q.support := by
    intro j hj
    by_contra no
    have zeroP : p.coeff j=0 := by by_contra hc; exact no (Finset.mem_union_left _ (Polynomial.mem_support_iff.mpr hc))
    have zeroQ : q.coeff j=0 := by by_contra hc; exact no (Finset.mem_union_right _ (Polynomial.mem_support_iff.mpr hc))
    exact (Polynomial.mem_support_iff.mp hj) (by simp [zeroP,zeroQ])
  exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

theorem power_order (x : ℝ) (m : ℕ) : rootMultiplicity x ((X-C x)^m)=m := by
  induction m with
  | zero => simp [rootMultiplicity_eq_zero]
  | succ m ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero x)) (X_sub_C_ne_zero x)),
      ih,rootMultiplicity_X_sub_C]
    simp

theorem oriented (x : ℝ) (hx : x≠0) (p q : Poly)
    (hp : p≠0) (small : p.support.card≤4) (other : q.support.card≤4)
    (order : rootMultiplicity x p ≤ rootMultiplicity x q ∨ q=0)
    (ne : p≠q) : rootMultiplicity x (p^3-q^3) ≤ 13 := by
  let Z : Poly := X-C x
  let r := rootMultiplicity x p
  have zr : Z≠0 := X_sub_C_ne_zero x
  have rp : r≤3 := by
    have := MirrorSparse.bound x hx p hp
    change rootMultiplicity x p ≤ 3
    omega
  have diff : p-q≠0 := sub_ne_zero.mpr ne
  have ds : rootMultiplicity x (p-q) ≤ 7 := by
    have := MirrorSparse.bound x hx (p-q) diff
    have := subcap p q
    omega
  obtain ⟨a,pa⟩ := pow_rootMultiplicity_dvd p x
  change p=Z^r*a at pa
  have au : a.eval x≠0 := by
    intro van
    obtain ⟨w,hw⟩ := (dvd_iff_isRoot.mpr van : Z ∣ a)
    have hh : (X-C x)^(r+1)∣p := by
      refine ⟨w,?_⟩
      rw [pa,hw]
      change _=Z^(r+1)*w
      rw [pow_succ]; ring
    have := (le_rootMultiplicity_iff hp).mpr hh
    change r+1≤r at this
    omega
  have dv : Z^r ∣ q := by
    by_cases zero : q=0
    · simp [zero]
    · exact (le_rootMultiplicity_iff zero).mp (order.resolve_right zero)
  obtain ⟨b,qb⟩ := dv
  let Q := a^2+a*b+b^2
  have unit : Q.eval x≠0 := by
    simp only [Q,eval_add,eval_pow,eval_mul]
    nlinarith [sq_pos_of_ne_zero au,sq_nonneg (a.eval x+2*b.eval x)]
  have qnz : Q≠0 := fun h => unit (by simp [h])
  have factor : p^3-q^3=(p-q)*Z^(2*r)*Q := by
    rw [pa,qb,show 2*r=r+r by omega,pow_add]
    dsimp only [Q]
    ring
  have pn : (p-q)*Z^(2*r)≠0 := mul_ne_zero diff (pow_ne_zero _ zr)
  rw [factor,rootMultiplicity_mul (mul_ne_zero pn qnz),rootMultiplicity_mul pn,
    rootMultiplicity_eq_zero unit]
  have ez : rootMultiplicity x (Z^(2*r))=2*r := power_order x _
  omega

theorem neg_order (x : ℝ) (v : Poly) : rootMultiplicity x (-v)=rootMultiplicity x v := by
  by_cases hn : v=0
  · simp [hn]
  have k : (-1 : Poly) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have kv : ¬ ((-1 : Poly).IsRoot x) := by simp [Polynomial.IsRoot]
  rw [←neg_one_mul,rootMultiplicity_mul (mul_ne_zero k hn),rootMultiplicity_eq_zero kv,Nat.zero_add]

theorem cube_difference (x : ℝ) (hx : x≠0) (p q : Poly)
    (sp : p.support.card≤4) (sq : q.support.card≤4) (ne : p≠q) :
    rootMultiplicity x (p^3-q^3) ≤ 13 := by
  by_cases hp : p=0
  · have hq : q≠0 := fun h => ne (hp.trans h.symm)
    have h := oriented x hx q p hq sq sp (Or.inr hp) ne.symm
    rw [←neg_sub (q^3) (p^3),neg_order]
    exact h
  by_cases ord : rootMultiplicity x p ≤ rootMultiplicity x q ∨ q=0
  · exact oriented x hx p q hp sp sq ord ne
  have hq : q≠0 := fun h => ord (Or.inr h)
  have rev : rootMultiplicity x q ≤ rootMultiplicity x p := by
    have nn : ¬ rootMultiplicity x p ≤ rootMultiplicity x q := fun h => ord (Or.inl h)
    omega
  have h := oriented x hx q p hq sq sp (Or.inl rev) ne.symm
  rw [←neg_sub (q^3) (p^3),neg_order]
  exact h

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192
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
def left : Poly := four 0 7 9 16 (-11) 88 (-88) 11
def right : Poly := four 1 4 12 15 (-24) 42 (-42) 24
def tail13 : Poly := (1331)*X^35 + (17303)*X^34 + (121121)*X^33 + (591781)*X^32 + (2242708)*X^31 + (6978244)*X^30 + (18491340)*X^29 + (42818292)*X^28 + (88312302)*X^27 + (164612206)*X^26 + (280440082)*X^25 + (440517922)*X^24 + (642394676)*X^23 + (874262732)*X^22 + (1114745828)*X^21 + (1335263748)*X^20 + (1504979928)*X^19 + (1597495560)*X^18 + (1597495560)*X^17 + (1504979928)*X^16 + (1335263748)*X^15 + (1114745828)*X^14 + (874262732)*X^13 + (642394676)*X^12 + (440517922)*X^11 + (280440082)*X^10 + (164612206)*X^9 + (88312302)*X^8 + (42818292)*X^7 + (18491340)*X^6 + (6978244)*X^5 + (2242708)*X^4 + (591781)*X^3 + (121121)*X^2 + (17303)*X^1 + (1331)*X^0
theorem factor13 : left^3-right^3=(X-C (1:ℝ))^13*tail13 := by
  have n11 : (C (11:ℝ) : ℝ[X])=11 := Polynomial.C_eq_natCast 11
  have n88 : (C (88:ℝ) : ℝ[X])=88 := Polynomial.C_eq_natCast 88
  have n24 : (C (24:ℝ) : ℝ[X])=24 := Polynomial.C_eq_natCast 24
  have n42 : (C (42:ℝ) : ℝ[X])=42 := Polynomial.C_eq_natCast 42
  simp [left,right,four,tail13,n11,n88,n24,n42] <;> ring
theorem sharp_pair :
    ∃ p q : Poly, p.support.card≤4 ∧ q.support.card≤4 ∧ p^3-q^3≠0 ∧ rootMultiplicity 1 (p^3-q^3)=13 := by
  refine ⟨left,right,?_,?_,?_⟩
  · simpa only [map_one,one_mul,left] using sparse 1 0 7 9 16 (-11) 88 (-88) 11
  · simpa only [map_one,one_mul,right] using sparse 1 1 4 12 15 (-24) 42 (-42) 24
  · have h : ¬tail13.IsRoot 1 := by
      change tail13.eval 1≠0
      norm_num [tail13]
    have hn : tail13≠0 := fun z => h (by simp [z])
    have prod := mul_ne_zero (pow_ne_zero 13 (X_sub_C_ne_zero (1:ℝ))) hn
    rw [factor13]
    exact ⟨prod,by rw [rootMultiplicity_mul prod,power_order,rootMultiplicity_eq_zero h,Nat.add_zero]⟩
end

end PEqualNP.Outside.L_gct_239.Mirror
