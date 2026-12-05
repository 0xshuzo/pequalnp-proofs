import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_236.Sparse239W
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
end PEqualNP.Outside.L_gct_236.Sparse239W
namespace PEqualNP.Outside.L_gct_236.Support239W
open Polynomial
variable {K : Type*} [Field K]

theorem splitMul {p q : K[X]} {k : ℕ} (hm : k∈(p*q).support) :
    ∃a∈p.support,∃b∈q.support,a+b=k := by
  classical
  have h := Polynomial.mem_support_iff.mp hm
  rw [coeff_mul] at h
  obtain ⟨⟨a,b⟩,hab,hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨a,Polynomial.mem_support_iff.mpr (left_ne_zero_of_mul hv),
    b,Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hv),by first | simpa using hab | exact Finset.HasAntidiagonal.mem_antidiagonal.mp hab | exact?⟩

end PEqualNP.Outside.L_gct_236.Support239W
namespace PEqualNP.Outside.L_gct_236.Shift
open Polynomial
abbrev Poly := ℝ[X]
noncomputable section

def Band (p : Poly) (a d k : ℕ) := ∀ n ∈ p.support, ∃ j ≤ k, n = a + j*d

def E (p : Poly) : Poly := X * derivative p

theorem bandE {p : Poly} {a d k : ℕ} (h : Band p a d k) : Band (E p) a d k := by
  intro i hi
  have eqn : E p = Sparse239W.kill 0 p := by simp [E,Sparse239W.kill]
  have nz := Polynomial.mem_support_iff.mp hi
  rw [eqn,Sparse239W.killCoeff] at nz
  exact h i (Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul nz))

theorem bandMul {p q : Poly} {a b d k l : ℕ} (hp : Band p a d k) (hq : Band q b d l) :
    Band (p*q) (a+b) d (k+l) := by
  intro i hi
  obtain ⟨u,hu,v,hv,eqn⟩ := Support239W.splitMul hi
  obtain ⟨j,hj,rfl⟩ := hp u hu
  obtain ⟨z,hz,rfl⟩ := hq v hv
  exact ⟨j+z,by omega,by rw [add_mul]; omega⟩

theorem bandAdd {p q : Poly} {a d k : ℕ} (hp : Band p a d k) (hq : Band q a d k) :
    Band (p+q) a d k := by
  intro i hi
  rcases Finset.mem_union.mp (Polynomial.support_add hi) with h|h
  · exact hp i h
  · exact hq i h

theorem bandSub {p q : Poly} {a d k : ℕ} (hp : Band p a d k) (hq : Band q a d k) :
    Band (p-q) a d k := by
  intro i hi
  by_cases h : i ∈ p.support
  · exact hp i h
  · apply hq
    have nz := Polynomial.mem_support_iff.mp hi
    have zp : p.coeff i = 0 := by simpa [Polynomial.mem_support_iff] using h
    apply Polynomial.mem_support_iff.mpr
    intro zq
    exact nz (by simp [coeff_sub,zp,zq])

theorem bandC {p : Poly} {a d k : ℕ} (r : ℝ) (hp : Band p a d k) :
    Band (C r*p) a d k := by
  intro i hi
  have nz := Polynomial.mem_support_iff.mp hi
  rw [coeff_C_mul] at nz
  exact hp i (Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul nz))

theorem bandSize {p : Poly} {a d k : ℕ} (hp : Band p a d k) : p.support.card ≤ k+1 := by
  classical
  have h : p.support ⊆ (Finset.range (k+1)).image (fun j => a+j*d) := by
    intro n hn
    obtain ⟨j,hj,e⟩ := hp n hn
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),e.symm⟩
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (by simp))

def det (a b c d e f g h i : Poly) := a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)
def W (p q r : Poly) := det p q r (E p) (E q) (E r) (E (E p)) (E (E q)) (E (E r))
def row0 (p : Poly) := p*p
def row1 (p : Poly) := C 3*(p*E p)
def row2 (p : Poly) := C 6*(E p*E p) + C 3*(p*E (E p))
def R (p q r : Poly) := det (row0 p) (row0 q) (row0 r) (row1 p) (row1 q) (row1 r)
  (row2 p) (row2 q) (row2 r)

theorem rows {p : Poly} {a d k : ℕ} (hp : Band p a d k) :
    Band (row0 p) (a+a) d (k+k) ∧ Band (row1 p) (a+a) d (k+k) ∧
    Band (row2 p) (a+a) d (k+k) :=
  ⟨bandMul hp hp,bandC _ (bandMul hp (bandE hp)),
    bandAdd (bandC _ (bandMul (bandE hp) (bandE hp))) (bandC _ (bandMul hp (bandE (bandE hp))))⟩

theorem bracket {p q r s : Poly} {a b d k l : ℕ}
    (hp : Band p a d k) (hq : Band q b d l) (hr : Band r b d l) (hs : Band s a d k) :
    Band (p*q-r*s) (a+b) d (k+l) := by
  rw [mul_comm r s]
  exact bandSub (bandMul hp hq) (bandMul hs hr)

theorem residualSize {p q r : Poly} {a b c d k l n : ℕ} (hp : Band p a d k)
    (hq : Band q b d l) (hr : Band r c d n) : (R p q r).support.card ≤ 2*(k+l+n)+1 := by
  obtain ⟨p0,p1,p2⟩ := rows hp
  obtain ⟨q0,q1,q2⟩ := rows hq
  obtain ⟨r0,r1,r2⟩ := rows hr
  have t0 := bandMul p0 (bracket q1 r2 r1 q2)
  have t1 := bandMul q0 (bracket p1 r2 r1 p2)
  have t2 := bandMul r0 (bracket p1 q2 q1 p2)
  simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] at t0 t1 t2
  have bound := bandSize (bandAdd (bandSub t0 t1) t2)
  change (R p q r).support.card ≤ _ at bound
  omega

theorem cubeE (p : Poly) : E (p^3) = p * row1 p := by
  have h : (C (3:ℝ):Poly)=3 := Polynomial.C_eq_natCast 3
  simp [E,row1,derivative_pow,h] <;> ring

theorem cubeEE (p : Poly) : E (E (p^3)) = p * row2 p := by
  rw [cubeE]
  have h3 : (C (3:ℝ):Poly)=3 := Polynomial.C_eq_natCast 3
  have h6 : (C (6:ℝ):Poly)=6 := Polynomial.C_eq_natCast 6
  simp [E,row1,row2,derivative_mul,h3,h6] <;> ring

theorem factor (p q r : Poly) : W (p^3) (q^3) (r^3) = (p*q*r)*R p q r := by
  unfold W R
  rw [cubeEE p,cubeEE q,cubeEE r,cubeE p,cubeE q,cubeE r]
  unfold det row0
  ring

theorem Eadd (p q : Poly) : E (p+q)=E p+E q := by simp [E,mul_add]
theorem replaceColumn (p q r : Poly) : W (p+q+r) q r=W p q r := by
  simp only [W,Eadd,det]
  ring

theorem columnDiv {u f q r : Poly} (h : u ∣ f) (h1 : u ∣ E f) (h2 : u ∣ E (E f)) :
    u ∣ W f q r := by
  obtain ⟨z0,h0⟩ := h
  obtain ⟨z1,h1⟩ := h1
  obtain ⟨z2,h2⟩ := h2
  refine ⟨det z0 q r z1 (E q) (E r) z2 (E (E q)) (E (E r)),?_⟩
  unfold W det
  rw [h2,h1,h0]
  ring

theorem Ediv (x : ℝ) (k : ℕ) (p : Poly) (h : (X-C x)^(k+1) ∣ p) :
    (X-C x)^k ∣ E p := by
  simpa [E,Sparse239W.kill] using Sparse239W.step p x 0 k h

theorem smoothGrid {p q r : Poly} {a b c d k l n : ℕ} {x : ℝ} (hx : x≠0)
    (hp : Band p a d k) (hq : Band q b d l) (hr : Band r c d n)
    (pv : p.eval x ≠ 0) (qv : q.eval x ≠ 0) (rv : r.eval x ≠ 0)
    (indep : W (p^3) (q^3) (r^3) ≠ 0) :
    rootMultiplicity x (p^3+q^3+r^3) ≤ 2*(k+l+n)+2 := by
  let F : Poly := p^3+q^3+r^3
  let N := 2*(k+l+n)
  change rootMultiplicity x F ≤ N+2
  by_contra! order
  have Fne : F ≠ 0 := by intro hf; simp [hf] at order
  have div : (X-C x)^((N+1+1)+1) ∣ F := (le_rootMultiplicity_iff Fne).mp (by omega)
  have div1 := Ediv x (N+1+1) F div
  have div2 := Ediv x (N+1) (E F) div1
  have cut (m : ℕ) : (X-C x:Poly)^m ∣ (X-C x)^(m+1) := ⟨X-C x, pow_succ _ _⟩
  have wdiv := columnDiv ((cut (N+1)).trans ((cut (N+1+1)).trans div)) ((cut (N+1)).trans div1) div2 (q := q^3) (r := r^3)
  rw [show W F (q^3) (r^3) = W (p^3) (q^3) (r^3) from replaceColumn _ _ _] at wdiv
  have mult := (le_rootMultiplicity_iff indep).mpr wdiv
  rw [factor] at indep mult
  have unit : (p*q*r).eval x ≠ 0 := by simpa using mul_ne_zero (mul_ne_zero pv qv) rv
  rw [rootMultiplicity_mul indep,rootMultiplicity_eq_zero unit,Nat.zero_add] at mult
  have small := Sparse239W.bound x hx (R p q r) (right_ne_zero_of_mul indep)
  have card := residualSize hp hq hr
  dsimp only [N] at mult
  omega


theorem derivativeDiv (x : ℝ) (p : Poly) (k : ℕ) (h : (X-C x)^k ∣ p) :
    (X-C x)^(k-1) ∣ E p := by
  cases k with
  | zero => simp
  | succ k => simpa using Ediv x k p h

theorem wrDvd (x : ℝ) (u v w : Poly) (a b c : ℕ)
    (hu : (X-C x)^a ∣ u) (hv : (X-C x)^b ∣ v) (hw : (X-C x)^c ∣ w) :
    (X-C x)^(a+b+c-3) ∣ W u v w := by
  let Z : Poly := X-C x
  let n := a+b+c-3
  have prod {i j k : ℕ} {f g h : Poly} (le : n ≤ i + j + k)
      (di : Z^i∣f) (dj : Z^j∣g) (dk : Z^k∣h) : Z^n∣f*g*h := by
    have d := mul_dvd_mul (mul_dvd_mul di dj) dk
    rw [←pow_add,←pow_add] at d
    exact (pow_dvd_pow Z le).trans d
  have u1 := derivativeDiv x u a hu
  have v1 := derivativeDiv x v b hv
  have w1 := derivativeDiv x w c hw
  have u2 := derivativeDiv x (E u) (a-1) u1
  have v2 := derivativeDiv x (E v) (b-1) v1
  have w2 := derivativeDiv x (E w) (c-1) w1
  have d0 := prod (by dsimp only [n]; omega) hu v1 w2
  have d1 := prod (by dsimp only [n]; omega) hu w1 v2
  have d2 := prod (by dsimp only [n]; omega) hv u1 w2
  have d3 := prod (by dsimp only [n]; omega) hv w1 u2
  have d4 := prod (by dsimp only [n]; omega) hw u1 v2
  have d5 := prod (by dsimp only [n]; omega) hw v1 u2
  have d := dvd_add (dvd_sub (dvd_sub d0 d1) (dvd_sub d2 d3)) (dvd_sub d4 d5)
  convert d using 1 <;> unfold W det <;> ring

theorem cubeOrder (x : ℝ) (p : Poly) (nz : p ≠ 0) :
    rootMultiplicity x (p^3)=3*rootMultiplicity x p := by
  rw [show p^3=(p*p)*p by ring,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero nz nz) nz),
    rootMultiplicity_mul (mul_ne_zero nz nz)]
  omega

theorem allOrdersGrid {p q r : Poly} {a b c d k l n : ℕ} {x : ℝ} (hx : x≠0)
    (hp : Band p a d k) (hq : Band q b d l) (hr : Band r c d n)
    (smallest : rootMultiplicity x p ≤ rootMultiplicity x q)
    (indep : W (p^3) (q^3) (r^3) ≠ 0) :
    rootMultiplicity x (p^3+q^3+r^3) ≤ 2*(k+l+n)+3 := by
  let F := p^3+q^3+r^3
  have equal := factor p q r
  have prodNZ : (p*q*r)*R p q r ≠ 0 := equal ▸ indep
  have pqrNZ := left_ne_zero_of_mul prodNZ
  have pqNZ := left_ne_zero_of_mul pqrNZ
  have qNZ := right_ne_zero_of_mul pqNZ
  have rNZ := right_ne_zero_of_mul pqrNZ
  have z := wrDvd x F (q^3) (r^3) _ _ _ (pow_rootMultiplicity_dvd F x)
      (pow_rootMultiplicity_dvd (q^3) x) (pow_rootMultiplicity_dvd (r^3) x)
  rw [show W F (q^3) (r^3)=W (p^3) (q^3) (r^3) from replaceColumn _ _ _,
    cubeOrder x q qNZ,cubeOrder x r rNZ] at z
  have lower := (le_rootMultiplicity_iff indep).mpr z
  rw [equal,rootMultiplicity_mul prodNZ,rootMultiplicity_mul pqrNZ,rootMultiplicity_mul pqNZ] at lower
  have upper := Sparse239W.bound x hx (R p q r) (right_ne_zero_of_mul prodNZ)
  have size := residualSize hp hq hr
  change rootMultiplicity x F ≤ _
  omega

def J (p q : Poly) := p*E q-q*E p

theorem Eprod (p q : Poly) : E (p*q)=p*E q+q*E p := by
  simp [E,derivative_mul]; ring
theorem Esub (p q : Poly) : E (p-q)=E p-E q := by simp [E,mul_sub]
theorem Jcombo (p q r : Poly) (s : ℝ) : J p (q-C s*r)=J p q-C s*J p r := by
  simp [J,E,derivative_sub,derivative_mul] <;> ring
theorem Jacobian (u v w : Poly) :
    J (J u v) (J u w)=u*W u v w := by
  simp only [W,det,J,Eprod,Esub]
  ring

theorem Jnonzero (p h : Poly) (x : ℝ) (hx : x≠0) (pv : p.eval x≠0)
    (hn : h≠0) (hz : h.eval x=0) : J p h ≠ 0 := by
  let Z : Poly := X-C x
  have div : Z∣h := dvd_iff_isRoot.mpr hz
  have lower : 1≤rootMultiplicity x h := (le_rootMultiplicity_iff hn).mpr (by simpa [Z] using div)
  cases eqr : rootMultiplicity x h with
  | zero => omega
  | succ m =>
    obtain ⟨q,eq⟩ := pow_rootMultiplicity_dvd h x
    rw [eqr] at eq
    change h=Z^(m+1)*q at eq
    have qv : q.eval x≠0 := by
      intro val
      obtain ⟨w,hw⟩ := (dvd_iff_isRoot.mpr val : Z ∣ q)
      have big : (X-C x)^(m+2)∣h := by
        refine ⟨w,?_⟩
        rw [eq,hw]
        change _=Z^(m+1+1)*w
        rw [pow_succ]; ring
      have more := (le_rootMultiplicity_iff hn).mpr big
      omega
    let U := p*X*C ((m+1:ℕ):ℝ)*q+Z*(p*X*derivative q-q*E p)
    have fac : J p h=Z^m*U := by
      unfold J
      rw [eq]
      change p*(X*derivative (Z^(m+1)*q))-Z^(m+1)*q*E p=Z^m*U
      rw [derivative_mul,derivative_pow]
      have dz : derivative Z=1 := by simp [Z]
      simp only [dz,Nat.add_sub_cancel,mul_one,pow_succ]
      dsimp only [U]
      ring
    have index : ((m+1:ℕ):ℝ)≠0 := by exact_mod_cast Nat.succ_ne_zero m
    have zv : Z.eval x=0 := by simp [Z]
    have uv : U.eval x≠0 := by
      simpa [U,zv] using mul_ne_zero (mul_ne_zero (mul_ne_zero pv hx) index) qv
    have unn : U≠0 := fun z => uv (by simp [z])
    rw [fac]
    exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero x)) unn

theorem proportional (p q : Poly) (pn : p≠0) (h : J p q=0) : ∃s : ℝ,q=C s*p := by
  have somewhere : ∃x : ℝ,x≠0 ∧ p.eval x≠0 := by
    by_contra! h
    have z : X*p=0 := by
      apply Polynomial.funext
      intro x
      by_cases hx : x=0
      · simp [hx]
      · simp [h x hx]
    exact mul_ne_zero X_ne_zero pn z
  obtain ⟨x,hx,pv⟩ := somewhere
  let s := q.eval x/p.eval x
  let H := q-C s*p
  have hv : H.eval x=0 := by
    simp [H,s,div_mul_cancel₀ _ pv]
  have z : H=0 := by
    by_contra hn
    have non := Jnonzero p H x hx pv hn hv
    apply non
    change J p (q-C s*p)=0
    rw [Jcombo,h,show J p p=0 by simp [J]]
    ring
  exact ⟨s,sub_eq_zero.mp z⟩

theorem depends (u v w : Poly) (un : u≠0) (van : W u v w=0) :
    (∃s : ℝ,v=C s*u) ∨ ∃s t : ℝ,w=C s*u+C t*v := by
  by_cases zero : J u v=0
  · exact Or.inl (proportional u v un zero)
  · have jj : J (J u v) (J u w)=0 := by rw [Jacobian,van,mul_zero]
    obtain ⟨t,ht⟩ := proportional _ _ zero jj
    have jw : J u (w-C t*v)=0 := by rw [Jcombo,ht,sub_self]
    obtain ⟨s,hs⟩ := proportional u _ un jw
    exact Or.inr ⟨s,t,by rw [← hs]; ring⟩

theorem twoCubes {p q : Poly} {a b d : ℕ} (hp : Band p a d 3) (hq : Band q b d 3)
    (x α β : ℝ) (hx : x≠0) : rootMultiplicity x (C α*p^3+C β*q^3)≤19 := by
  let F := C α*p^3+C β*q^3
  by_cases n : F=0
  · change rootMultiplicity x F≤19; simp [n]
  have size (f : Poly) (a : ℕ) (s : ℝ) (h : Band f a d 3) : (C s*f^3).support.card≤10 := by
    rw [show f^3=f*f*f by ring]
    exact bandSize (bandC _ (bandMul (bandMul h h) h))
  have card : F.support.card≤20 := by
    have sub : (C α*p^3+C β*q^3).support ⊆ (C α*p^3).support ∪ (C β*q^3).support := Polynomial.support_add
    have u := Finset.card_le_card sub
    have v := Finset.card_union_le (C α*p^3).support (C β*q^3).support
    have z0 := size p a α hp
    have z1 := size q b β hq
    change (C α*p^3+C β*q^3).support.card≤20
    omega
  have z := Sparse239W.bound x hx F n
  change rootMultiplicity x F≤19
  omega

end
end PEqualNP.Outside.L_gct_236.Shift
namespace PEqualNP.Outside.L_gct_236.TwoDirections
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
  have small := PEqualNP.Outside.L_gct_236.Sparse239W.bound x hx f ff
  have cap := (Finset.card_le_card sub).trans (Finset.card_union_le f.support g.support)
  have dg := PEqualNP.Outside.L_gct_236.Sparse239W.bound x hx (f+g) nfg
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
    have h := PEqualNP.Outside.L_gct_236.Sparse239W.bound x hx g gn
    omega
  by_cases gg : g=0
  · subst g
    simp only [zero_pow (by decide : 3 ≠ 0),add_zero] at nz ⊢
    rw [cubeOrder _ ff]
    have h := PEqualNP.Outside.L_gct_236.Sparse239W.bound x hx f ff
    omega
  rcases le_total (rootMultiplicity x f) (rootMultiplicity x g) with h|h
  · exact ordered f g x hx ff gg h fs gs nz
  · rw [add_comm] at nz ⊢
    exact ordered g f x hx gg ff h gs fs nz

end PEqualNP.Outside.L_gct_236.TwoDirections

namespace PEqualNP.Outside.L_gct_236.RankTwo
open Polynomial
abbrev P := ℝ[X]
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

end PEqualNP.Outside.L_gct_236.RankTwo

namespace PEqualNP.Outside.L_gct_236.Shift
open Polynomial
noncomputable section
theorem smoothVal {p q r : Poly} {a b c d k l n : ℕ} {x : ℝ} (hx : x≠0)
    (hp : Band p a d k) (hq : Band q b d l) (hr : Band r c d n)
    (pv : rootMultiplicity x p = 0) (qv : rootMultiplicity x q = 0) (rv : rootMultiplicity x r = 0)
    (indep : W (p^3) (q^3) (r^3) ≠ 0) :
    rootMultiplicity x (p^3+q^3+r^3) ≤ 2*(k+l+n)+2 := by
  let F : Poly := p^3+q^3+r^3
  let N := 2*(k+l+n)
  change rootMultiplicity x F ≤ N+2
  by_contra! order
  have Fne : F ≠ 0 := by intro hf; simp [hf] at order
  have div : (X-C x)^((N+1+1)+1) ∣ F := (le_rootMultiplicity_iff Fne).mp (by omega)
  have div1 := Ediv x (N+1+1) F div
  have div2 := Ediv x (N+1) (E F) div1
  have cut (m : ℕ) : (X-C x:Poly)^m ∣ (X-C x)^(m+1) := ⟨X-C x, pow_succ _ _⟩
  have wdiv := columnDiv ((cut (N+1)).trans ((cut (N+1+1)).trans div)) ((cut (N+1)).trans div1) div2 (q := q^3) (r := r^3)
  rw [show W F (q^3) (r^3) = W (p^3) (q^3) (r^3) from replaceColumn _ _ _] at wdiv
  have mult := (le_rootMultiplicity_iff indep).mpr wdiv
  rw [factor] at indep mult
  have nzpqr := left_ne_zero_of_mul indep
  have nzpq := left_ne_zero_of_mul nzpqr
  rw [rootMultiplicity_mul indep, rootMultiplicity_mul nzpqr, rootMultiplicity_mul nzpq,
    pv,qv,rv] at mult
  have small := Sparse239W.bound x hx (R p q r) (right_ne_zero_of_mul indep)
  have card := residualSize hp hq hr
  dsimp only [N] at mult
  omega


theorem singularVal {p q r : Poly} {a b c d k l n : ℕ} {x : ℝ} (hx : x≠0)
    (hp : Band p a d k) (hq : Band q b d l) (hr : Band r c d n)
    (smallest : rootMultiplicity x p ≤ rootMultiplicity x q)
    (sing : 0 < rootMultiplicity x q ∨ 0 < rootMultiplicity x r)
    (indep : W (p^3) (q^3) (r^3) ≠ 0) :
    rootMultiplicity x (p^3+q^3+r^3) ≤ 2*(k+l+n)+2 := by
  let F := p^3+q^3+r^3
  have equal := factor p q r
  have prodNZ : (p*q*r)*R p q r ≠ 0 := equal ▸ indep
  have pqrNZ := left_ne_zero_of_mul prodNZ
  have pqNZ := left_ne_zero_of_mul pqrNZ
  have qNZ := right_ne_zero_of_mul pqNZ
  have rNZ := right_ne_zero_of_mul pqrNZ
  have z := wrDvd x F (q^3) (r^3) _ _ _ (pow_rootMultiplicity_dvd F x)
      (pow_rootMultiplicity_dvd (q^3) x) (pow_rootMultiplicity_dvd (r^3) x)
  rw [show W F (q^3) (r^3)=W (p^3) (q^3) (r^3) from replaceColumn _ _ _,
    cubeOrder x q qNZ,cubeOrder x r rNZ] at z
  have lower := (le_rootMultiplicity_iff indep).mpr z
  rw [equal,rootMultiplicity_mul prodNZ,rootMultiplicity_mul pqrNZ,rootMultiplicity_mul pqNZ] at lower
  have upper := Sparse239W.bound x hx (R p q r) (right_ne_zero_of_mul prodNZ)
  have size := residualSize hp hq hr
  change rootMultiplicity x F ≤ _
  omega


theorem independentBound {p q r : Poly} {a b c d k l n : ℕ} {x : ℝ} (hx : x≠0)
    (hp : Band p a d k) (hq : Band q b d l) (hr : Band r c d n)
    (small : rootMultiplicity x p ≤ rootMultiplicity x q)
    (nz : W (p^3) (q^3) (r^3) ≠ 0) :
    rootMultiplicity x (p^3+q^3+r^3) ≤ 2*(k+l+n)+2 := by
  by_cases sing : 0 < rootMultiplicity x q ∨ 0 < rootMultiplicity x r
  · exact singularVal hx hp hq hr small sing nz
  · exact smoothVal hx hp hq hr (by omega) (by omega) (by omega) nz

theorem shiftedBound {p q r : Poly} {a b c d k l n : ℕ} {x : ℝ} (hx : x≠0)
    (hp : Band p a d k) (hq : Band q b d l) (hr : Band r c d n)
    (ps : p.support.card≤4) (qs : q.support.card≤4) (rs : r.support.card≤4) :
    rootMultiplicity x (p^3+q^3+r^3) ≤ max 13 (2*(k+l+n)+2) := by
  by_cases Fz : p^3+q^3+r^3=0
  · simp [Fz]
  by_cases wn : W (p^3) (q^3) (r^3)=0
  · have two (s t : ℝ) (f g : Poly) (fs : f.support.card≤4) (gs : g.support.card≤4)
        (eq : p^3+q^3+r^3=C s*f^3+C t*g^3) :
        rootMultiplicity x (p^3+q^3+r^3)≤13 := by
      have nz : C s*f^3+C t*g^3≠0 := eq ▸ Fz
      rw [eq]
      exact PEqualNP.Outside.L_gct_236.RankTwo.weightedTwo s t x f g hx fs gs nz
    refine le_trans ?_ (Nat.le_max_left _ _)
    by_cases pn : p^3=0
    · apply two 1 1 q r qs rs
      simp [pn]
    rcases depends _ _ _ pn wn with ⟨s,hs⟩|⟨s,t,ht⟩
    · apply two (1+s) 1 p r ps rs
      rw [hs]; simp <;> ring
    · apply two (1+s) (1+t) p q ps qs
      rw [ht]; simp <;> ring
  · refine le_trans ?_ (Nat.le_max_right _ _)
    rcases le_total (rootMultiplicity x p) (rootMultiplicity x q) with h|h
    · exact independentBound hx hp hq hr h wn
    · have wn' : W (q^3) (p^3) (r^3) ≠ 0 := by
        have eq : W (q^3) (p^3) (r^3) = -W (p^3) (q^3) (r^3) := by unfold W det; ring
        rwa [eq,neg_ne_zero]
      simpa only [add_comm (q^3) (p^3),Nat.add_comm l k] using independentBound hx hq hp hr h wn'

theorem signedFourteen {p q r : Poly} {a b c d k l n : ℕ} {x : ℝ} (hx : x≠0)
    (hp : Band p a d k) (hq : Band q b d l) (hr : Band r c d n)
    (ps : p.support.card≤3) (qs : q.support.card≤3) (rs : r.support.card≤3)
    (cap : k+l+n≤6) (s t u : ℝ) :
    rootMultiplicity x (C s*p^3+C t*q^3+C u*r^3) ≤ 14 := by
  obtain ⟨S,hS⟩:=PEqualNP.Outside.L_gct_236.RankTwo.realCube s
  obtain ⟨T,hT⟩:=PEqualNP.Outside.L_gct_236.RankTwo.realCube t
  obtain ⟨U,hU⟩:=PEqualNP.Outside.L_gct_236.RankTwo.realCube u
  have e : C s*p^3+C t*q^3+C u*r^3=(C S*p)^3+(C T*q)^3+(C U*r)^3 := by
    simp [mul_pow,←map_pow,hS,hT,hU]
  rw [e]
  have h:=shiftedBound hx (bandC S hp) (bandC T hq) (bandC U hr)
    (PEqualNP.Outside.L_gct_236.RankTwo.scaleSmall S p (by omega))
    (PEqualNP.Outside.L_gct_236.RankTwo.scaleSmall T q (by omega))
    (PEqualNP.Outside.L_gct_236.RankTwo.scaleSmall U r (by omega))
  omega
end
end PEqualNP.Outside.L_gct_236.Shift
