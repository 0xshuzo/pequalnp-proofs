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

namespace PEqualNP.Outside.L_gct_238.RankTwo
open Polynomial
abbrev P := ℝ[X]
noncomputable def form (a b c : ℝ) (p q : P) := C a*p^3+C b*q^3+C c*(p+q)^3

theorem regular (a b c t x : ℝ) (p D : P) (pb : p.eval x ≠ 0)
    (dx : D.eval x=0) (dn : D≠0) (bn : b≠0) (cn : c≠0) :
    rootMultiplicity x (form a b c p (C t*p+D)) ≤ 2*rootMultiplicity x D := by
  let A := a+b*t^3+c*(1+t)^3
  let B := 3*(b*t^2+c*(1+t)^2)
  let H := 3*(b*t+c*(1+t))
  let J := b+c
  have equ : form a b c p (C t*p+D)=C A*p^3+C B*p^2*D+C H*p*D^2+C J*D^3 := by
    have three : (C (3:ℝ):P)=3 := Polynomial.C_eq_natCast 3
    simp [form,A,B,H,J,map_add,map_mul,map_pow,three]
    ring
  rw [equ]
  by_cases az : A=0
  · rw [az,map_zero,zero_mul,zero_add]
    by_cases bz : B=0
    · have hpos : H≠0 := by
        intro hz
        dsimp [B] at bz
        dsimp [H] at hz
        have cc : c*(1+t)=0 := by linear_combination bz/3-t*hz/3
        have tt : 1+t=0 := (mul_eq_zero.mp cc).resolve_left cn
        rw [tt, mul_zero,add_zero] at hz
        have t1 : t= -1 := by linarith
        rw [t1] at hz
        apply bn
        linarith
      let L := C H*p+C J*D
      have lv : L.eval x ≠ 0 := by simpa [L,dx] using mul_ne_zero hpos pb
      have ln : L≠0 := fun h => lv (by simp [h])
      have fac : C B*p^2*D+C H*p*D^2+C J*D^3=D*D*L := by rw [bz]; dsimp [L]; simp; ring
      rw [fac,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero dn dn) ln),
        rootMultiplicity_mul (mul_ne_zero dn dn),rootMultiplicity_eq_zero lv]
      omega
    · let L := C B*p^2+C H*p*D+C J*D^2
      have lv : L.eval x ≠ 0 := by simpa [L,dx] using mul_ne_zero bz (pow_ne_zero 2 pb)
      have ln : L≠0 := fun h => lv (by simp [h])
      have fac : C B*p^2*D+C H*p*D^2+C J*D^3=D*L := by dsimp [L];ring
      rw [fac,rootMultiplicity_mul (mul_ne_zero dn ln),rootMultiplicity_eq_zero lv]
      omega
  · have hn : (C A*p^3+C B*p^2*D+C H*p*D^2+C J*D^3).eval x ≠ 0 := by
      simpa [dx] using mul_ne_zero az (pow_ne_zero 3 pb)
    rw [rootMultiplicity_eq_zero hn]
    omega
theorem unionSix (p q : P)
    (ps : p.support.card≤4) (qs : q.support.card≤4) (hs : (p+q).support.card≤4) :
    (p.support ∪ q.support).card≤6 := by
  classical
  let A := p.support
  let B := q.support
  have sub : (A∪B)\(A∩B) ⊆ (p+q).support := by
    intro j hj
    obtain ⟨hu,hi⟩ := Finset.mem_sdiff.mp hj
    apply Polynomial.mem_support_iff.mpr
    change (p+q).coeff j≠0
    rw [coeff_add]
    rcases Finset.mem_union.mp hu with hp|hq
    · have hn : j∉B := fun h => hi (Finset.mem_inter.mpr ⟨hp,h⟩)
      have v : q.coeff j=0 := by by_contra h; exact hn (Polynomial.mem_support_iff.mpr h)
      simpa [v] using (Polynomial.mem_support_iff.mp hp)
    · have hn : j∉A := fun h => hi (Finset.mem_inter.mpr ⟨h,hq⟩)
      have v : p.coeff j=0 := by by_contra h; exact hn (Polynomial.mem_support_iff.mpr h)
      simpa [v] using (Polynomial.mem_support_iff.mp hq)
  have inc : A∩B ⊆ A∪B := by intro j hj; exact Finset.mem_union_left _ (Finset.mem_inter.mp hj).1
  have cap := (Finset.card_le_card sub).trans hs
  have cnt := Finset.card_sdiff_add_card_eq_card inc
  have sum := Finset.card_union_add_card_inter A B
  change A.card≤4 at ps
  change B.card≤4 at qs
  change (A∪B).card≤6
  omega

theorem adapted (a b c x : ℝ) (f g : P) (xx : x ≠ 0) (bn : b≠0) (cn : c≠0)
    (fnz : f ≠ 0) (gnz : g ≠ 0) (ind : ∀ t : ℝ, g ≠ C t*f)
    (fo : rootMultiplicity x f ≤ rootMultiplicity x g)
    (fs : f.support.card≤4) (gs : g.support.card≤4) (hs : (f+g).support.card≤4)
    (nz : form a b c f g ≠ 0) : rootMultiplicity x (form a b c f g)≤13 := by
  classical
  let m := rootMultiplicity x f
  let U := (X-C x)^m
  have un : U≠0 := pow_ne_zero m (X_sub_C_ne_zero x)
  obtain ⟨p,hp,hpr⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd fnz x
  change f=U*p at hp
  have pb : p.eval x ≠ 0 := fun h => hpr (dvd_iff_isRoot.mpr h)
  obtain ⟨q,hq⟩ := (le_rootMultiplicity_iff gnz).mp fo
  change g=U*q at hq
  let t := q.eval x / p.eval x
  let D := q-C t*p
  have dx : D.eval x=0 := by simp [D,t,div_mul_cancel₀ _ pb]
  have link : g-C t*f=U*D := by rw [hp,hq]; dsimp [D];ring
  have dphys : g-C t*f≠0 := sub_ne_zero.mpr (ind t)
  have dn : D≠0 := by intro z; apply dphys; rw [link,z,mul_zero]
  have dsub : (g-C t*f).support ⊆ f.support∪g.support := by
    intro j h
    by_contra v
    have nf : f.coeff j=0 := by by_contra z; exact v (Finset.mem_union_left _ (Polynomial.mem_support_iff.mpr z))
    have ng : g.coeff j=0 := by by_contra z; exact v (Finset.mem_union_right _ (Polynomial.mem_support_iff.mpr z))
    exact (Polynomial.mem_support_iff.mp h) (by simp [coeff_sub,coeff_C_mul,nf,ng])
  have dcard := (Finset.card_le_card dsub).trans (unionSix f g fs gs hs)
  have small := Sparse238.bound x xx (g-C t*f) dphys
  have fsmall := Sparse238.bound x xx f fnz
  have um : rootMultiplicity x U=m := by
    have nz' : U*p≠0 := hp ▸ fnz
    change rootMultiplicity x U=rootMultiplicity x f
    rw [hp,rootMultiplicity_mul nz',rootMultiplicity_eq_zero pb,Nat.add_zero]
  have dm : rootMultiplicity x (g-C t*f)=m+rootMultiplicity x D := by
    rw [link,rootMultiplicity_mul (mul_ne_zero un dn),um]
  have qu : q=C t*p+D := by dsimp [D];ring
  have formEq : form a b c f g=U^3*form a b c p (C t*p+D) := by
    rw [hp,hq,←qu]; simp only [form];ring
  have fn : U^3*form a b c p (C t*p+D)≠0 := by rwa [←formEq]
  have u3 : rootMultiplicity x (U^3)=3*m := by
    have e : U^3=(U*U)*U := by ring
    rw [e,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero un un) un),rootMultiplicity_mul (mul_ne_zero un un),um]
    omega
  have bd := regular a b c t x p D pb dx dn bn cn
  rw [formEq,rootMultiplicity_mul fn,u3]
  change m < _ at fsmall
  omega

theorem distinctDirections (a b c x : ℝ) (p q : P) (hx : x≠0)
    (an : a≠0) (bn : b≠0) (cn : c≠0) (pn : p≠0) (qn : q≠0)
    (ind : ∀t:ℝ,q≠C t*p) (rev : ∀t:ℝ,p≠C t*q)
    (ps : p.support.card≤4) (qs : q.support.card≤4) (ss : (p+q).support.card≤4)
    (nz : form a b c p q≠0) : rootMultiplicity x (form a b c p q)≤13 := by
  rcases le_total (rootMultiplicity x p) (rootMultiplicity x q) with h|h
  · exact adapted a b c x p q hx bn cn pn qn ind h ps qs ss nz
  · have eq : form a b c p q=form b a c q p := by simp only [form];ring
    rw [eq] at nz ⊢
    exact adapted b a c x q p hx an cn qn pn rev h qs ps (by simpa [add_comm] using ss) nz

end PEqualNP.Outside.L_gct_238.RankTwo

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

namespace PEqualNP.Outside.L_gct_238.RankTwo
open Polynomial
theorem realCube (a : ℝ) : ∃ t:ℝ, t^3=a := by
  have cube (w : ℝ) (hw : 0≤w) : ∃r:ℝ,r^3=w := by
    by_cases hz : w=0
    · exact ⟨0,by simp [hz]⟩
    have pos : 0<w := lt_of_le_of_ne hw (Ne.symm hz)
    have upper : w<(w+1)^3 := by nlinarith [sq_nonneg w,mul_nonneg (sq_nonneg w) hw]
    have cont : Continuous (fun t : ℝ => t^3) := continuous_id.pow 3
    obtain ⟨r,_,he⟩ := intermediate_value_Ioo (show (0:ℝ)≤w+1 by linarith) cont.continuousOn
      (show w∈Set.Ioo ((0:ℝ)^3) ((w+1)^3) from ⟨by simpa using pos,upper⟩)
    exact ⟨r,he⟩
  by_cases h : 0≤a
  · exact cube a h
  · obtain ⟨r,rr⟩ := cube (-a) (by linarith)
    exact ⟨-r,by calc
      (-r)^3 = -(r^3) := by ring
      _ = a := by rw [rr,neg_neg]⟩

theorem scaleSmall (t : ℝ) (p : P) (sp : p.support.card≤4) : (C t*p).support.card≤4 := by
  apply le_trans (Finset.card_le_card (t:=p.support) ?_) sp
  intro j hj
  apply Polynomial.mem_support_iff.mpr
  have v := Polynomial.mem_support_iff.mp hj
  rw [coeff_C_mul] at v
  exact right_ne_zero_of_mul v

theorem weightedTwo (a b x : ℝ) (p q : P) (hx : x≠0) (ps : p.support.card≤4)
    (qs : q.support.card≤4) (nz : C a*p^3+C b*q^3≠0) :
    rootMultiplicity x (C a*p^3+C b*q^3)≤13 := by
  obtain ⟨u,hu⟩ := realCube a
  obtain ⟨v,hv⟩ := realCube b
  have rep : C a*p^3+C b*q^3=(C u*p)^3+(C v*q)^3 := by simp [mul_pow,←map_pow,hu,hv]
  rw [rep] at nz ⊢
  exact TwoDirections.two (C u*p) (C v*q) x hx (scaleSmall u p ps) (scaleSmall v q qs) nz

theorem dependent (a b c x t : ℝ) (p q : P) (hx : x≠0) (ps : p.support.card≤4)
    (rel : q=C t*p) (nz : form a b c p q≠0) : rootMultiplicity x (form a b c p q)≤13 := by
  let k := a+b*t^3+c*(1+t)^3
  have eq : form a b c p q=C k*p^3+C (0:ℝ)*p^3 := by
    rw [rel];simp [form,k,map_add,map_mul,map_pow];ring
  rw [eq] at nz ⊢
  exact weightedTwo k 0 x p p hx ps ps nz

theorem pencil (a b c x : ℝ) (p q : P) (hx : x≠0) (an : a≠0) (bn : b≠0) (cn : c≠0)
    (ps : p.support.card≤4) (qs : q.support.card≤4) (ss : (p+q).support.card≤4)
    (nz : form a b c p q≠0) : rootMultiplicity x (form a b c p q)≤13 := by
  by_cases t : ∃ v:ℝ,q=C v*p
  · obtain ⟨v,hv⟩:=t;exact dependent a b c x v p q hx ps hv nz
  by_cases s : ∃ v:ℝ,p=C v*q
  · obtain ⟨v,hv⟩:=s
    have eq : form a b c p q=form b a c q p := by simp only [form];ring
    rw [eq] at nz ⊢
    exact dependent b a c x v q p hx qs hv nz
  have pn : p≠0 := by intro z; exact s ⟨0,by simp [z]⟩
  have qn : q≠0 := by intro z; exact t ⟨0,by simp [z]⟩
  exact distinctDirections a b c x p q hx an bn cn pn qn
    (fun v e => t ⟨v,e⟩) (fun v e => s ⟨v,e⟩) ps qs ss nz

/-- All input orders and proportionalities in the real span of two physical cubands. -/
theorem rankTwo (a b c u v x : ℝ) (p q r : P) (hx : x≠0)
    (an : a≠0) (bn : b≠0) (cn : c≠0) (rel : r=C u*p+C v*q)
    (ps : p.support.card≤4) (qs : q.support.card≤4) (rs : r.support.card≤4)
    (nz : C a*p^3+C b*q^3+C c*r^3≠0) :
    rootMultiplicity x (C a*p^3+C b*q^3+C c*r^3)≤13 := by
  by_cases un : u=0
  · have eq : C a*p^3+C b*q^3+C c*r^3=C a*p^3+C (b+c*v^3)*q^3 := by
      rw [rel,un];simp [map_add,map_mul,map_pow];ring
    rw [eq] at nz ⊢
    exact weightedTwo a (b+c*v^3) x p q hx ps qs nz
  by_cases vn : v=0
  · have eq : C a*p^3+C b*q^3+C c*r^3=C (a+c*u^3)*p^3+C b*q^3 := by
      rw [rel,vn];simp [map_add,map_mul,map_pow];ring
    rw [eq] at nz ⊢
    exact weightedTwo (a+c*u^3) b x p q hx ps qs nz
  have scaling (k t : ℝ) (f : P) (tn : t≠0) : C (k/t^3)*(C t*f)^3=C k*f^3 := by
    rw [mul_pow,←map_pow,←mul_assoc,←map_mul,div_mul_cancel₀ _ (pow_ne_zero 3 tn)]
  have eq : form (a/u^3) (b/v^3) c (C u*p) (C v*q)=C a*p^3+C b*q^3+C c*r^3 := by
    rw [form,scaling a u p un,scaling b v q vn,rel]
  rw [←eq] at nz ⊢
  exact pencil _ _ c x _ _ hx (div_ne_zero an (pow_ne_zero _ un))
    (div_ne_zero bn (pow_ne_zero _ vn)) cn (scaleSmall u p ps) (scaleSmall v q qs) (rel ▸ rs) nz

end PEqualNP.Outside.L_gct_238.RankTwo
