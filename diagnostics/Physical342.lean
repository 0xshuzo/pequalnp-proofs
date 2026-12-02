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
namespace Euler238
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

noncomputable def iter : ℕ → K[X] → K[X]
  | 0,p => p
  | k+1,p => iter k (Sparse238.kill 0 p)

theorem coefficient (k : ℕ) (p : K[X]) (j : ℕ) :
    (iter k p).coeff j = (j:K)^k*p.coeff j := by
  induction k generalizing p with
  | zero => simp [iter]
  | succ k ih => rw [iter,ih,Sparse238.killCoeff]; simp [pow_succ]; ring

theorem add (k : ℕ) (a b : K[X]) : iter k (a+b)=iter k a+iter k b := by
  ext i
  simp [coefficient,coeff_add,mul_add]

theorem fsum {I : Type*} (T : Finset I) (p : I → K[X]) (k : ℕ) :
    iter k (∑i∈T,p i)=∑i∈T,iter k (p i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp; ext j; simp [coefficient]
  | insert i T hi ih => simp [hi,add,ih]

theorem mon (t : K) (a k : ℕ) :
    iter k (C t*X^a)=C ((a:K)^k*t)*X^a := by
  ext j
  rw [coefficient,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  by_cases h : j=a <;> simp [h]

theorem vanishing (p : K[X]) (x : K) (k : ℕ) (dv : (X-C x)^(k+1)∣p) : (iter k p).eval x=0 := by
  induction k generalizing p with
  | zero =>
    obtain ⟨f,h⟩ := dv
    simp [iter,h]
  | succ k ih =>
    exact ih _ (Sparse238.step p x 0 (k+1) dv)

theorem full {I : Type*} (T : Finset I) (w : I → K) (e : I → ℕ) (p : K[X]) (x : K)
    (reps : p=∑i∈T,C (w i)*X^(e i))
    (nz : p≠0) (k : ℕ) (high : k<rootMultiplicity x p) :
    ∑i∈T,((e i:K)^k*w i)*x^(e i)=0 := by
  have h := vanishing p x k ((le_rootMultiplicity_iff nz).mp high)
  rw [reps,fsum] at h
  simpa only [mon,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using h

theorem triple {I : Type*} (T : Finset I) (s : K) (w : I → K) (e : I → ℕ) :
    C s*(∑i∈T,C (w i)*X^(e i))^3 =
    ∑i∈T,∑j∈T,∑h∈T,C (s*w i*w j*w h)*X^(e i+e j+e h) := by
  simp only [pow_succ,pow_zero,one_mul,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro h hh
  simp [pow_add]
  ring

theorem cubeMoments (s : Fin 3 → K) (g : Fin 3 → K[X]) (x : K) (k : ℕ)
    (nz : (∑i,C (s i)*g i^3)≠0) (high : k<rootMultiplicity x (∑i,C (s i)*g i^3)) :
    ∑i,∑a∈(g i).support,∑b∈(g i).support,∑c∈(g i).support,
      ((a+b+c:ℕ):K)^k*(s i*(g i).coeff a*(g i).coeff b*(g i).coeff c)*x^(a+b+c)=0 := by
  have v := vanishing _ x k ((le_rootMultiplicity_iff nz).mp high)
  have term (i : Fin 3) : C (s i)*g i^3=
      ∑a∈(g i).support,∑b∈(g i).support,∑c∈(g i).support,
      C (s i*(g i).coeff a*(g i).coeff b*(g i).coeff c)*X^(a+b+c) := by
    have d : g i=∑a∈(g i).support,C ((g i).coeff a)*X^a := by
      first | exact (g i).as_sum_support_C_mul_X_pow | exact?
    conv_lhs => rw [d]
    exact triple _ _ _ _ 
  simp only [term,fsum,mon,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] at v
  exact v
end Euler238



namespace PEqualNP.Outside.Rational238
open Finset

def factor (e : Nat) : List Nat → Int
  | [] => 1
  | a::as => ((e : Int)-a)*factor e as

theorem factor_zero {e : Nat} {xs : List Nat} (h : e∈xs) : factor e xs=0 := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with eq|hm
    · simp [eq,factor]
    · simp [factor,ih hm]

theorem factor_ne {e : Nat} {xs : List Nat} (h : e∉xs) : factor e xs≠0 := by
  induction xs with
  | nil => simp [factor]
  | cons a xs ih =>
    have ne : e≠a := fun eq => h (List.mem_cons.mpr (Or.inl eq))
    have nt : e∉xs := fun hn => h (List.mem_cons.mpr (Or.inr hn))
    have nz : (e:Int)-(a:Int)≠0 := sub_ne_zero.mpr (by exact_mod_cast ne)
    exact mul_ne_zero nz (ih nt)

noncomputable def moment (S : Finset Nat) (w : Nat → ℝ) (n : Nat) :=
  ∑ e ∈ S,w e * (e:ℝ)^n

noncomputable def elim : List Nat → (Nat → ℝ) → Nat → ℝ
  | [],f,n => f n
  | a::as,f,n => elim as f (n+1) - a*elim as f n

theorem expansion (xs : List Nat) (S : Finset Nat) (w : Nat→ℝ) (n : Nat) :
    elim xs (moment S w) n = ∑ e ∈ S,w e*(e:ℝ)^n*(factor e xs:ℝ) := by
  induction xs generalizing n with
  | nil => simp [elim,moment,factor]
  | cons a xs ih =>
    rw [elim,ih,ih,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    simp only [factor,Int.cast_mul,Int.cast_sub,Int.cast_natCast,pow_succ]
    ring

theorem top (xs : List Nat) (f : Nat→ℝ) (n : Nat)
    (h : ∀j,n≤j → j<n+xs.length → f j=0) :
    elim xs f n = f (n+xs.length) := by
  induction xs generalizing n with
  | nil => simp [elim]
  | cons a xs ih =>
    simp only [List.length_cons] at h ⊢
    rw [elim,ih (n+1) (by intro j lo hi; exact h j (by omega) (by omega)),
        ih n (by intro j lo hi; exact h j lo (by omega)),h (n+xs.length) (by omega) (by omega)]
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- At maximal sparse contact the real amplitudes are one scalar times explicit rationals. -/
theorem ray (S : Finset Nat) (w : Nat→ℝ) (j : Nat) (hj : j∈S)
    (low : ∀n,n<S.card-1 → moment S w n=0) :
    w j = (((factor j (S.erase j).toList : ℚ)⁻¹ : ℚ):ℝ) * moment S w (S.card-1) := by
  let xs := (S.erase j).toList
  have len : xs.length=S.card-1 := by simp [xs,Finset.card_erase_of_mem hj]
  have z : ∀ n, 0≤n → n<0+xs.length → moment S w n=0 := by
    intro n _ hn
    exact low n (by simpa [len] using hn)
  have ex := expansion xs S w 0
  rw [top xs (moment S w) 0 z] at ex
  simp only [Nat.zero_add,len,pow_zero,mul_one] at ex
  rw [Finset.sum_eq_single j] at ex
  · have nt : j∉xs := by simp [xs]
    have hn : (factor j xs:ℝ)≠0 := by exact_mod_cast factor_ne nt
    change w j=(((factor j xs:ℚ)⁻¹:ℚ):ℝ)*moment S w (S.card-1)
    rw [ex]
    push_cast
    field_simp
  · intro k hk ne
    have mem : k∈xs := by simpa [xs] using Finset.mem_erase.mpr ⟨ne,hk⟩
    simp [factor_zero mem]
  · exact fun h => (h hj).elim

end PEqualNP.Outside.Rational238


namespace PEqualNP.Outside.Rational238
open Polynomial
/-- Each effective coefficient at a maximal positive-root contact lies on the same rational ray,
including the contribution x^e at an arbitrary nonzero real test point. -/
theorem physical (p : ℝ[X]) (x : ℝ) (nz : p ≠ 0) (xx : x≠0)
    (maximal : p.rootMultiplicity x = p.support.card - 1) :
    ∃ c : ℝ,c≠0 ∧ ∀ j ∈ p.support, ∃ t : ℚ, p.coeff j * x^j = (t:ℝ)*c := by
  let S := p.support
  let w := fun j => p.coeff j*x^j
  have rep : p=∑j ∈ p.support,C (p.coeff j)*X^j := p.as_sum_support_C_mul_X_pow
  have low (n : Nat) (hn : n<S.card-1) : moment S w n=0 := by
    have high : n<p.rootMultiplicity x := by rw [maximal];exact hn
    have h := Euler238.full p.support p.coeff id p x rep nz n high
    simpa [S,w,moment,mul_comm,mul_left_comm,mul_assoc] using h
  let c := moment S w (S.card-1)
  have forms (j : Nat) (hj : j∈S) : ∃ t : ℚ,w j=(t:ℝ)*c := by
    refine ⟨(factor j (S.erase j).toList : ℚ)⁻¹,ray S w j hj low⟩
  have ne : c≠0 := by
    intro z
    apply nz
    ext j
    by_cases hj : j∈S
    · obtain ⟨t,h⟩ := forms j hj
      change p.coeff j*x^j=(t:ℝ)*c at h
      rw [z,mul_zero] at h
      simpa using (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ xx)
    · have h : p.coeff j=0 := by
        by_contra hn
        exact hj (Polynomial.mem_support_iff.mpr hn)
      simpa using h
  exact ⟨c,ne,forms⟩
end PEqualNP.Outside.Rational238
namespace Tangent238
open Polynomial
abbrev Poly := ℝ[X]
noncomputable def avg (t : ℝ) (p q : Poly) := C t*p+C (1-t)*q
noncomputable def diff (p q : Poly) := p-q
noncomputable def normal (t : ℝ) (p q h : Poly) := h-avg t p q
noncomputable def form (t : ℝ) (p q h : Poly) := C t*p^3+C (1-t)*q^3-h^3

theorem balance (x : ℝ) (A B : Poly) (a : A≠0) (b : B≠0) (f : A-B≠0)
    (left : rootMultiplicity x A < rootMultiplicity x (A-B))
    (right : rootMultiplicity x B < rootMultiplicity x (A-B)) :
    rootMultiplicity x A=rootMultiplicity x B := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|lt
  · let k := rootMultiplicity x A+1
    have d1 : (X-C x)^k ∣ A-B := (le_rootMultiplicity_iff f).mp left
    have d2 : (X-C x)^k ∣ B := (le_rootMultiplicity_iff b).mp lt
    have d3 := dvd_add d1 d2
    rw [sub_add_cancel] at d3
    have z := (le_rootMultiplicity_iff a).mpr d3
    change rootMultiplicity x A+1≤rootMultiplicity x A at z
    omega
  · let k := rootMultiplicity x B+1
    have d1 : (X-C x)^k ∣ A-B := (le_rootMultiplicity_iff f).mp right
    have d2 : (X-C x)^k ∣ A := (le_rootMultiplicity_iff a).mp lt
    have d3 := dvd_sub d2 d1
    have eqn : A-(A-B)=B := by ring
    rw [eqn] at d3
    have z := (le_rootMultiplicity_iff b).mpr d3
    change rootMultiplicity x B+1≤rootMultiplicity x B at z
    omega

end Tangent238
namespace Mixed238
open Polynomial
abbrev P := ℝ[X]

theorem pure (x : ℝ) (n : ℕ) : rootMultiplicity x ((X-C x)^n)=n := by
  classical
  have px : (X-C x : P)≠0 := X_sub_C_ne_zero x
  induction n with
  | zero => simp [rootMultiplicity_eq_zero]
  | succ n ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n px) px),ih,rootMultiplicity_X_sub_C]
    simp

theorem unpack (p : P) (x : ℝ) (nz : p≠0) (r : ℕ) (hp : rootMultiplicity x p=r) :
    ∃v,(p=(X-C x)^r*v) ∧ v.eval x≠0 := by
  have d := pow_rootMultiplicity_dvd p x
  rw [hp] at d
  obtain ⟨v,hv⟩ := d
  refine ⟨v,hv,?_⟩
  intro z
  obtain ⟨t,ht⟩ := (dvd_iff_isRoot.mpr z : X-C x∣v)
  have d : (X-C x)^(r+1)∣p := ⟨t,by rw [hv,ht,pow_succ];ring⟩
  have h := (le_rootMultiplicity_iff nz).mpr d
  omega

theorem cubeOrder (p : P) (x : ℝ) (nz : p≠0) :
    rootMultiplicity x (p^3)=3*rootMultiplicity x p := by
  have a := mul_ne_zero nz nz
  have b := mul_ne_zero a nz
  have eq : p^3=p*p*p := by ring
  rw [eq,rootMultiplicity_mul b,rootMultiplicity_mul a]
  omega

theorem quadOrder (p q : P) (x : ℝ) (pn : p≠0) (qn : q≠0) (r : ℕ)
    (pr : rootMultiplicity x p=r) (qr : rootMultiplicity x q=r) :
    p^2-p*q+q^2≠0 ∧ rootMultiplicity x (p^2-p*q+q^2)=2*r := by
  obtain ⟨v,pv,vx⟩ := unpack p x pn r pr
  obtain ⟨w,qw,wx⟩ := unpack q x qn r qr
  let U := v^2-v*w+w^2
  have ux : U.eval x≠0 := by
    simp only [U,eval_add,eval_sub,eval_pow,eval_mul]
    nlinarith [sq_nonneg (v.eval x-2*w.eval x),sq_pos_of_ne_zero vx]
  have un : U≠0 := fun e => ux (by simp [e])
  have fac : p^2-p*q+q^2=(X-C x)^(r+r)*U := by rw [pv,qw,pow_add];dsimp [U];ring
  have prod := mul_ne_zero (pow_ne_zero (r+r) (X_sub_C_ne_zero x)) un
  rw [fac]
  exact ⟨prod,by rw [rootMultiplicity_mul prod,pure,rootMultiplicity_eq_zero ux];omega⟩

theorem sixteen (p q h : P) (x : ℝ) (xx : x≠0) (ps : p.support.card≤4)
    (qs : q.support.card≤4) (hs : h.support.card≤4) (pn : p≠0) (qn : q≠0) (hn : h≠0)
    (r c : ℕ) (pr : rootMultiplicity x p=r) (qr : rootMultiplicity x q=r)
    (hr : rootMultiplicity x h=c) (nz : p^3+q^3-h^3≠0)
    (high : 16≤rootMultiplicity x (p^3+q^3-h^3)) :
    p+q≠0 ∧ rootMultiplicity x (p+q)+2*r=3*c ∧ rootMultiplicity x (p+q)≤7 := by
  have capP := Sparse238.bound x xx p pn
  have capH := Sparse238.bound x xx h hn
  have co := cubeOrder h x hn
  have hc : h^3≠0 := pow_ne_zero 3 hn
  have div : (X-C x)^16∣p^3+q^3-h^3 := (le_rootMultiplicity_iff nz).mp high
  have nu : p+q≠0 := by
    intro z
    have fac : p^3+q^3=(p+q)*(p^2-p*q+q^2) := by ring
    rw [fac,z,zero_mul,zero_sub] at div
    have dl : (X-C x)^16∣h^3 := by simpa using div
    have bad := (le_rootMultiplicity_iff hc).mpr dl
    omega
  obtain ⟨nn,order⟩ := quadOrder p q x pn qn r pr qr
  have fac : p^3+q^3=(p+q)*(p^2-p*q+q^2) := by ring
  have nt : p^3+q^3≠0 := fac ▸ mul_ne_zero nu nn
  have sumord : rootMultiplicity x (p^3+q^3)=rootMultiplicity x (p+q)+2*r := by
    rw [fac,rootMultiplicity_mul (mul_ne_zero nu nn),order]
  have sc : (p+q).support.card≤p.support.card+q.support.card :=
    (Finset.card_le_card Polynomial.support_add).trans (Finset.card_union_le _ _)
  have count := Sparse238.bound x xx (p+q) nu
  have same := Tangent238.balance x (p^3+q^3) (h^3) nt hc nz (by omega) (by omega)
  exact ⟨nu,by omega,by omega⟩


theorem physical342 (p q h : P) (x : ℝ) (xx : x≠0) (ps : p.support.card≤3)
    (qs : q.support.card≤4) (hs : h.support.card≤4) (pn : p≠0) (qn : q≠0) (hn : h≠0)
    (pr : rootMultiplicity x p=0) (qr : rootMultiplicity x q=0) (hr : rootMultiplicity x h=2)
    (nz : p^3+q^3-h^3≠0) (high : 16≤rootMultiplicity x (p^3+q^3-h^3)) :
    p.support.card=3 ∧ q.support.card=4 ∧ Disjoint p.support q.support ∧
    ∃ c : ℝ,c≠0 ∧ (∀ j∈p.support,∃ t:ℚ,p.coeff j*x^j=(t:ℝ)*c) ∧
      (∀ j∈q.support,∃ t:ℚ,q.coeff j*x^j=(t:ℝ)*c) := by
  obtain ⟨ds,order,_⟩ := sixteen p q h x xx (by omega) qs hs pn qn hn 0 2 pr qr hr nz high
  have lower := Sparse238.bound x xx (p+q) ds
  have a : (p+q).support.card≤(p.support∪q.support).card := Finset.card_le_card Polynomial.support_add
  have b := Finset.card_union_add_card_inter p.support q.support
  have dis : Disjoint p.support q.support := by
    apply Finset.disjoint_iff_inter_eq_empty.mpr
    apply Finset.card_eq_zero.mp
    omega
  have maximal : rootMultiplicity x (p+q)=(p+q).support.card-1 := by omega
  obtain ⟨c,cn,ray⟩ := PEqualNP.Outside.Rational238.physical (p+q) x ds xx maximal
  refine ⟨by omega,by omega,dis,c,cn,?_,?_⟩
  · intro j hj
    have nq : q.coeff j=0 := by
      by_contra ne
      exact Finset.disjoint_left.mp dis hj (Polynomial.mem_support_iff.mpr ne)
    have hp := Polynomial.mem_support_iff.mp hj
    have eq : (p+q).coeff j=p.coeff j := by simp [coeff_add,nq]
    have H := ray j (Polynomial.mem_support_iff.mpr (eq.symm ▸ hp))
    simpa only [eq] using H
  · intro j hj
    have np : p.coeff j=0 := by
      by_contra ne
      exact Finset.disjoint_left.mp dis (Polynomial.mem_support_iff.mpr ne) hj
    have hq := Polynomial.mem_support_iff.mp hj
    have eq : (p+q).coeff j=q.coeff j := by simp [coeff_add,np]
    have H := ray j (Polynomial.mem_support_iff.mpr (eq.symm ▸ hq))
    simpa only [eq] using H

end Mixed238
