import PEqualNP.Defs
namespace PEqualNP.Outside.Sparse239W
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
end PEqualNP.Outside.Sparse239W
namespace PEqualNP.Outside.Support239W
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

end PEqualNP.Outside.Support239W
namespace PEqualNP.Outside.Grid239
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

end
end PEqualNP.Outside.Grid239
