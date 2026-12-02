import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_236.Minority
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

theorem kill_ne_zero (p : ℝ[X]) (x : ℝ) (hx : 0 < x) (a k : ℕ)
    (nz : p ≠ 0) (dvd : (X - C x)^(k+1) ∣ p) : kill a p ≠ 0 := by
  intro z
  have hv : p.eval x = 0 := by obtain ⟨q,rfl⟩ := dvd; simp
  have form := singletonCase p a z
  have ev := congrArg (Polynomial.eval x) form
  rw [hv] at ev
  simp only [eval_mul,eval_C,eval_pow,eval_X] at ev
  have ha : p.coeff a ≠ 0 := by
    intro h
    rw [h] at form
    exact nz (by simpa using form)
  exact (mul_ne_zero ha (pow_ne_zero _ hx.ne')) ev.symm

theorem noPower (x : ℝ) (hx : 0<x) (S : Finset ℕ) (p : ℝ[X]) (nz : p ≠ 0)
    (pos : ∀ j, j∉S → 0≤p.coeff j) : ¬ (X-C x)^(2*S.card+1) ∣ p := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty =>
    intro dv
    have ev : p.eval x = 0 := by
      obtain ⟨q,rfl⟩ := dv
      simp
    have ne : p.support.Nonempty := by
      by_contra neg
      apply nz
      ext j
      by_contra hj
      exact neg ⟨j,Polynomial.mem_support_iff.mpr (by simpa using hj)⟩
    have large : 0 < p.eval x := by
      rw [Polynomial.eval_eq_sum,Polynomial.sum_def]
      apply Finset.sum_pos _ ne
      intro j hj
      exact mul_pos (lt_of_le_of_ne (pos j (by simp)) (Ne.symm (Polynomial.mem_support_iff.mp hj))) (pow_pos hx j)
    exact (ne_of_gt large) ev
  | @insert a S ha ih =>
    intro dv
    let k := 2*S.card+1
    have hsize : 2*(insert a S).card+1 = (k+1)+1 := by
      rw [Finset.card_insert_of_notMem ha]
      dsimp [k]
      omega
    rw [hsize] at dv
    have once := step p x a (k+1) dv
    have twice := step (kill a p) x a k once
    have nz1 := kill_ne_zero p x hx a (k+1) nz dv
    have nz2 := kill_ne_zero (kill a p) x hx a k nz1 once
    apply ih _ nz2 _ twice
    intro j hj
    rw [killCoeff,killCoeff,←mul_assoc,←sq]
    by_cases hja : j = a
    · subst j
      simp
    · exact mul_nonneg (sq_nonneg _) (pos j (by simp [hja,hj]))

theorem bound (x : ℝ) (hx : 0<x) (S : Finset ℕ) (p : ℝ[X]) (nz : p ≠ 0)
    (pos : ∀ j, j∉S → 0≤p.coeff j) : p.rootMultiplicity x ≤ 2*S.card := by
  by_contra! h
  exact noPower x hx S p nz pos ((le_rootMultiplicity_iff nz).mp h)

theorem threeMons (p : ℝ[X]) (hp : p.support.card≤3) :
    ∃ (e : Fin 3 → ℕ) (a : Fin 3 → ℝ), p=∑i,C (a i)*X^(e i) := by
  have one (q : ℝ[X]) (n : ℕ) (hc : q.support.card ≤ n+1) : q.eraseLead.support.card≤n := by
    by_cases z : q=0
    · simp [z]
    · have h := Polynomial.card_support_eraseLead_add_one z
      omega
  have r := one p 2 hp
  have t := one p.eraseLead 1 r
  have u := one p.eraseLead.eraseLead 0 t
  have h0 : p.eraseLead.eraseLead.eraseLead=0 := Polynomial.card_support_eq_zero.mp (by omega)
  have split (q : ℝ[X]) : q.eraseLead+C q.leadingCoeff*X^q.natDegree=q := by
    rw [Polynomial.C_mul_X_pow_eq_monomial]
    exact q.eraseLead_add_monomial_natDegree_leadingCoeff
  refine ⟨![p.eraseLead.eraseLead.natDegree,p.eraseLead.natDegree,p.natDegree],
    ![p.eraseLead.eraseLead.leadingCoeff,p.eraseLead.leadingCoeff,p.leadingCoeff],?_⟩
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  have v := split p.eraseLead.eraseLead
  rw [h0,zero_add] at v
  rw [v,split p.eraseLead]
  exact (split p).symm

end PEqualNP.Outside.L_gct_236.Minority

namespace PEqualNP.Outside.L_gct_236.AtomSigns
open Polynomial
abbrev Slot := Option (Fin 3 × Fin 3)
def exponent (d : Fin 3 → ℕ) : Slot → ℕ
  | none => d 0 + d 1 + d 2
  | some (i,j) => d i + d i + d j
noncomputable def weight (a : Fin 3 → ℝ) : Slot → ℝ
  | none => 6*(a 0*a 1*a 2)
  | some (i,j) => (if i=j then 1 else 3) * (a i)^2 * a j

theorem expand (d : Fin 3 → ℕ) (a : Fin 3 → ℝ) :
    (∑ i,C (a i)*X^(d i))^3 = ∑ t:Slot,C (weight a t)*X^(exponent d t) := by
  simp [Fintype.sum_option,Fintype.sum_prod_type,Fin.sum_univ_three,weight,exponent,
    pow_add,map_mul,map_pow,map_ofNat]
  <;> ring

def flag (b : Fin 3 → Bool) : Slot → Bool
  | none => (b 0 ^^ b 1) ^^ b 2
  | some (_,j) => b j
def consistent (b : Bool) (r : ℝ) : Prop := if b then r≤0 else 0≤r

theorem times {x y : ℝ} {b c : Bool} (h : consistent b x) (k : consistent c y) :
    consistent (b ^^ c) (x*y) := by
  cases b <;> cases c <;> simp [consistent] at *
  · exact mul_nonneg h k
  · exact mul_nonpos_of_nonneg_of_nonpos h k
  · exact mul_nonpos_of_nonpos_of_nonneg h k
  · exact mul_nonneg_of_nonpos_of_nonpos h k

theorem slotSigns (a : Fin 3 → ℝ) (b : Fin 3 → Bool) (h : ∀i,consistent (b i) (a i))
    (t : Slot) : consistent (flag b t) (weight a t) := by
  cases t with
  | none =>
    have base : consistent false (6:ℝ) := by norm_num [consistent]
    have triple := times (times (h 0) (h 1)) (h 2)
    simpa [flag,weight] using times base triple
  | some v =>
    obtain ⟨i,j⟩ := v
    have pos : consistent false ((if i=j then (1:ℝ) else 3) * (a i)^2) := by
      change 0 ≤ (if i=j then (1:ℝ) else 3) * (a i)^2
      split_ifs <;> positivity
    simpa [weight,flag] using times pos (h j)

def count (b : Fin 3 → Bool) (v : Bool) : ℕ :=
  (Finset.univ.filter (fun t : Slot => flag b t = v)).card

theorem counts (b : Fin 3 → Bool) :
    count b true + count b false = 10 ∧ ∃ k≤5,count b true=2*k := by
  have eqn : b = ![b 0,b 1,b 2] := by funext i; fin_cases i <;> rfl
  have all : ∀ a c d : Bool, count ![a,c,d] true + count ![a,c,d] false = 10 ∧
      (count ![a,c,d] true=0 ∨ count ![a,c,d] true=4 ∨
       count ![a,c,d] true=6 ∨ count ![a,c,d] true=10) := by decide +kernel
  have row := all (b 0) (b 1) (b 2)
  rw [←eqn] at row
  refine ⟨row.1,?_⟩
  rcases row.2 with z|z|z|z
  · exact ⟨0,by decide,by omega⟩
  · exact ⟨2,by decide,by omega⟩
  · exact ⟨3,by decide,by omega⟩
  · exact ⟨5,by decide,by omega⟩

theorem minorityFlag (b : Fin 3 → Fin 3 → Bool) : ∃ v : Bool, (∑ i,count (b i) v) ≤ 14 := by
  obtain ⟨h0,k0,_,e0⟩ := counts (b 0)
  obtain ⟨h1,k1,_,e1⟩ := counts (b 1)
  obtain ⟨h2,k2,_,e2⟩ := counts (b 2)
  by_cases h : (∑ i,count (b i) true) ≤ 14
  · exact ⟨true,h⟩
  · refine ⟨false,?_⟩
    simp only [Fin.sum_univ_three] at h ⊢
    omega
end PEqualNP.Outside.L_gct_236.AtomSigns

namespace PEqualNP.Outside.L_gct_236.ParityBound
open Polynomial AtomSigns
theorem sumCoeff {τ : Type*} (u : Finset τ) (f : τ → ℝ[X]) (j : ℕ) :
    (∑ i∈u,f i).coeff j=∑ i∈u,(f i).coeff j := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih => simp [ha,coeff_add,ih]

theorem positiveAway {ι κ : Type*} [Fintype ι] [Fintype κ] (d : ι → κ → ℕ) (a : ι → κ → ℝ)
    (S : Finset ℕ) (good : ∀i t,d i t ∉S → 0≤a i t) (j : ℕ) (hj : j ∉S) :
    0≤(∑i,∑t,C (a i t)*X^(d i t)).coeff j := by
  classical
  simp only [sumCoeff]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro t _
  by_cases eq : d i t = j
  · simpa [coeff_C_mul_X_pow,eq] using good i t (by simpa [eq] using hj)
  · simp [coeff_C_mul_X_pow,eq,Ne.symm eq]

theorem unsigned (g : Fin 3 → ℝ[X]) (small : ∀i,(g i).support.card≤3)
    (nz : (∑i,(g i)^3) ≠ 0) (x : ℝ) (hx : 0<x) :
    rootMultiplicity x (∑i,(g i)^3)≤28 := by
  classical
  choose e a rep using fun i => Minority.threeMons (g i) (small i)
  let w (i : Fin 3) (t : Slot) := weight (a i) t
  let d (i : Fin 3) (t : Slot) := exponent (e i) t
  let b (i j : Fin 3) := decide (a i j<0)
  have signs (i : Fin 3) (t : Slot) : consistent (flag (b i) t) (w i t) := by
    apply slotSigns
    intro j
    by_cases hs : a i j<0
    · simp [b,consistent,hs,le_of_lt hs]
    · simp [b,consistent,hs,le_of_not_gt hs]
  have repr : (∑i,(g i)^3) = ∑i,∑t,C (w i t)*X^(d i t) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [rep i]
    exact expand (e i) (a i)
  obtain ⟨v,cap⟩ := minorityFlag b
  let K (i : Fin 3) := Finset.univ.filter (fun t : Slot => flag (b i) t = v)
  let S := Finset.univ.biUnion (fun i => (K i).image (d i))
  have sz : S.card ≤ 14 := calc
    S.card ≤ ∑i,((K i).image (d i)).card := Finset.card_biUnion_le
    _ ≤ ∑i,(K i).card := Finset.sum_le_sum (fun i _ => Finset.card_image_le)
    _ ≤ 14 := cap
  have dif (i : Fin 3) (t : Slot) (hn : d i t∉S) : flag (b i) t ≠ v := by
    intro same
    have mem : t ∈ K i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩
    exact hn (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ mem⟩)
  cases vv : v with
  | true =>
    have good (i : Fin 3) (t : Slot) (out : d i t∉S) : 0≤ w i t := by
      have ne := dif i t out
      rw [vv] at ne
      have z := signs i t
      cases hh : flag (b i) t <;> simp_all [consistent]
    have main := Minority.bound x hx S _ (by rwa [← repr]) (positiveAway d w S good)
    rw [repr]
    omega
  | false =>
    let F : ℝ[X] := ∑i,(g i)^3
    have negrep : -F = ∑i,∑t,C (-w i t)*X^(d i t) := by
      change -(∑i,(g i)^3) = _
      rw [repr]
      simp only [map_neg,neg_mul,Finset.sum_neg_distrib]
    have good (i : Fin 3) (t : Slot) (out : d i t∉S) : 0≤ -(w i t) := by
      have ne := dif i t out
      rw [vv] at ne
      have z := signs i t
      cases hh : flag (b i) t <;> simp_all [consistent]
    have pos (j : ℕ) (hj : j∉S) : 0≤(-F).coeff j := by
      rw [negrep]
      exact positiveAway d (fun i t => -w i t) S good j hj
    have nb := Minority.noPower x hx S (-F) (neg_ne_zero.mpr nz) pos
    change rootMultiplicity x F ≤ 28
    by_contra! high
    have k : 2*S.card+1 ≤ rootMultiplicity x F := by omega
    exact nb (dvd_neg.mpr ((le_rootMultiplicity_iff nz).mp k))

theorem physical28 (s : Fin 3 → ℝ) (g : Fin 3 → ℝ[X])
    (ss : ∀i,s i = 1 ∨ s i = -1) (small : ∀i,(g i).support.card≤3)
    (nz : (∑i,C (s i)*(g i)^3) ≠ 0) (x : ℝ) (hx : 0<x) :
    rootMultiplicity x (∑i,C (s i)*(g i)^3)≤28 := by
  classical
  let q (i : Fin 3) := C (s i)*g i
  have equal : (∑i,C (s i)*(g i)^3) = ∑i,(q i)^3 := by
    apply Finset.sum_congr rfl
    intro i _
    rcases ss i with z|z <;> simp [q,z] <;> ring
  have shape (i) : (q i).support.card≤3 := by
    apply le_trans (Finset.card_le_card (t := (g i).support) ?_) (small i)
    intro j hj
    apply Polynomial.mem_support_iff.mpr
    have h := Polynomial.mem_support_iff.mp hj
    change (C (s i)*g i).coeff j ≠ 0 at h
    rw [coeff_C_mul] at h
    exact right_ne_zero_of_mul h
  rw [equal] at nz ⊢
  exact unsigned q shape nz x hx

end PEqualNP.Outside.L_gct_236.ParityBound
