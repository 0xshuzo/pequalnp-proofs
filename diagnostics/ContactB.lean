import Mathlib
import PEqualNP.Defs

-- Sparse multiplicity, support enumeration and binary factorization adapted from the public L-gct-238 scratch.
namespace PEqualNP.Outside.L_gct_236.Sparse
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
end PEqualNP.Outside.L_gct_236.Sparse
namespace PEqualNP.Outside.L_gct_236.Support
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

theorem label (S : Finset ℕ) (small : S.card≤3) :
    ∃ f : Fin 3 → ℕ,∀a∈S,∃i,f i=a := by
  classical
  let e := Fintype.equivFin S
  let idx (a : S) : Fin 3 := ⟨(e a).val,lt_of_lt_of_le (e a).isLt (by simpa using small)⟩
  let pick (i : Fin 3) : ℕ := if h : ∃a:S,idx a=i then (Classical.choose h).val else 0
  refine ⟨pick,?_⟩
  intro a ha
  let v : S := ⟨a,ha⟩
  have z : ∃u:S,idx u=idx v := ⟨v,rfl⟩
  refine ⟨idx v,?_⟩
  change (if h : ∃u:S,idx u=idx v then (Classical.choose h).val else 0)=a
  rw [dif_pos z]
  have same : Classical.choose z=v := e.injective (Fin.ext (congrArg (fun w : Fin 3 => w.val) (Classical.choose_spec z)))
  exact congrArg Subtype.val same

def triples : Finset (Fin 3 × Fin 3 × Fin 3) := Finset.univ.filter (fun t => t.1≤t.2.1 ∧ t.2.1≤t.2.2)
theorem number : triples.card=10 := by decide +kernel

theorem ordered (f : Fin 3 → ℕ) (i j k : Fin 3) :
    ∃t∈triples, f t.1+f t.2.1+f t.2.2=f i+f j+f k := by
  have pick (a b c : Fin 3) (ab : a≤b) (bc : b≤c)
      (eqn : f a+f b+f c=f i+f j+f k) : ∃t∈triples,f t.1+f t.2.1+f t.2.2=f i+f j+f k :=
    ⟨(a,b,c),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ab,bc⟩,eqn⟩
  rcases le_total i j with ij|ji
  · rcases le_total j k with jk|kj
    · exact pick i j k ij jk rfl
    · rcases le_total i k with ik|ki
      · exact pick i k j ik kj (by omega)
      · exact pick k i j ki ij (by omega)
  · rcases le_total i k with ik|ki
    · exact pick j i k ji ik (by omega)
    · rcases le_total j k with jk|kj
      · exact pick j k i jk ki (by omega)
      · exact pick k j i kj ji (by omega)

theorem cube (p : K[X]) (small : p.support.card≤3) : (p^3).support.card≤10 := by
  classical
  obtain ⟨f,repr⟩ := label p.support small
  let total (t : Fin 3 × Fin 3 × Fin 3) := f t.1+f t.2.1+f t.2.2
  have sub : (p^3).support ⊆ triples.image total := by
    intro k hk
    have eqn : p^3=(p*p)*p := by ring
    rw [eqn] at hk
    obtain ⟨u,hu,c,hc,e⟩ := splitMul hk
    obtain ⟨a,ha,b,hb,ab⟩ := splitMul hu
    obtain ⟨i,hi⟩ := repr a ha
    obtain ⟨j,hj⟩ := repr b hb
    obtain ⟨l,hl⟩ := repr c hc
    obtain ⟨t,ht,ts⟩ := ordered f i j l
    exact Finset.mem_image.mpr ⟨t,ht,by change f t.1+f t.2.1+f t.2.2=k; omega⟩
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  simpa [number] using bound

theorem constantMul (s : K) (p : K[X]) : (C s*p).support⊆p.support := by
  intro j hj
  apply Polynomial.mem_support_iff.mpr
  have h := Polynomial.mem_support_iff.mp hj
  rw [coeff_C_mul] at h
  exact right_ne_zero_of_mul h

theorem terms (s : Fin 3 → K) (g : Fin 3 → K[X]) (small : ∀i,(g i).support.card≤3) :
    (∑i,C (s i)*g i^3).support.card≤30 := by
  classical
  let S (i : Fin 3) := (g i^3).support
  have sub : (∑ i,C (s i)*g i^3).support⊆Finset.univ.biUnion S := by
    intro j hj
    have h := Polynomial.mem_support_iff.mp hj
    have some : ∃i,(C (s i)*g i^3).coeff j≠0 := by
      by_contra! z
      exact h (by simp [Fin.sum_univ_three,coeff_add,z])
    obtain ⟨i,hc⟩ := some
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,constantMul _ _ (Polynomial.mem_support_iff.mpr hc)⟩
  calc
    _ ≤ (Finset.univ.biUnion S).card := Finset.card_le_card sub
    _ ≤ ∑i, (S i).card := Finset.card_biUnion_le
    _ ≤ ∑_i : Fin 3,10 := Finset.sum_le_sum (fun i _ => cube _ (small i))
    _ = 30 := by decide

theorem general (s : Fin 3 → ℝ) (g : Fin 3 → ℝ[X]) (small : ∀ i,(g i).support.card ≤ 3)
    (x : ℝ) (positive : 0 < x) (nz : (∑ i,C (s i)*g i^3) ≠ 0) :
    rootMultiplicity x (∑ i,C (s i)*g i^3) ≤ 29 := by
  have a := PEqualNP.Outside.L_gct_236.Sparse.bound x positive.ne' _ nz
  have b := terms s g small
  omega

end PEqualNP.Outside.L_gct_236.Support
namespace PEqualNP.Outside.L_gct_236.Binary
open Polynomial
variable {K : Type*} [Field K] [IsAlgClosed K]

noncomputable def lin (a b : K) (u v : K[X]) := C a*u + C b*v

theorem quad (a b c : K) (u v : K[X]) :
    ∃ a₁ b₁ a₂ b₂ : K,
      C a*u^2+C b*u*v+C c*v^2 = lin a₁ b₁ u v*lin a₂ b₂ u v := by
  by_cases ha : a=0
  · exact ⟨0,1,b,c,by simp [ha,lin] <;> ring⟩
  let f : K[X] := C a*X^2+C b*X+C c
  have top : f.coeff 2=a := by simp [f,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  have deg : f.degree≠0 := by
    intro hz
    have eq := eq_C_of_degree_le_zero (le_of_eq hz)
    have bad := congrArg (fun z : K[X] => z.coeff 2) eq
    change f.coeff 2=(C (f.coeff 0)).coeff 2 at bad
    rw [top] at bad
    exact ha (by simpa [coeff_C] using bad)
  obtain ⟨r,hr⟩ := (IsAlgClosed.splits f).exists_eval_eq_zero deg
  have eqn : a*r^2+b*r+c=0 := by simpa [f] using hr
  have hc : c= -(r*(b+a*r)) := by linear_combination eqn
  refine ⟨1,-r,a,b+a*r,?_⟩
  rw [hc]
  simp [lin] <;> ring

theorem cubic (a b c d : K) (u v : K[X]) :
    ∃ a₁ b₁ a₂ b₂ a₃ b₃ : K,
      C a*u^3+C b*u^2*v+C c*u*v^2+C d*v^3 =
      lin a₁ b₁ u v*lin a₂ b₂ u v*lin a₃ b₃ u v := by
  by_cases ha : a=0
  · obtain ⟨e,f,g,h,fac⟩ := quad b c d u v
    refine ⟨e,f,g,h,0,1,?_⟩
    rw [←fac]
    simp [ha,lin] <;> ring
  let f : K[X] := C a*X^3+C b*X^2+C c*X+C d
  have top : f.coeff 3=a := by simp [f,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  have deg : f.degree≠0 := by
    intro hz
    have eq := eq_C_of_degree_le_zero (le_of_eq hz)
    have bad := congrArg (fun z : K[X] => z.coeff 3) eq
    change f.coeff 3=(C (f.coeff 0)).coeff 3 at bad
    rw [top] at bad
    exact ha (by simpa [coeff_C] using bad)
  obtain ⟨r,hr⟩ := (IsAlgClosed.splits f).exists_eval_eq_zero deg
  have eqn : a*r^3+b*r^2+c*r+d=0 := by simpa [f] using hr
  have hd : d= -(r*(c+b*r+a*r^2)) := by linear_combination eqn
  obtain ⟨e,f',g,h,fac⟩ := quad a (b+a*r) (c+b*r+a*r^2) u v
  refine ⟨e,f',g,h,1,-r,?_⟩
  rw [←fac,hd]
  simp [lin] <;> ring
end PEqualNP.Outside.L_gct_236.Binary
namespace PEqualNP.Outside.L_gct_236.Pencil
open Polynomial
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem supportLin (a b : K) (u v : K[X]) :
    (PEqualNP.Outside.L_gct_236.Binary.lin a b u v).support ⊆ u.support ∪ v.support := by
  intro j hj
  have h := Polynomial.support_add hj
  rcases Finset.mem_union.mp h with ha|hb
  · exact Finset.mem_union_left _ (PEqualNP.Outside.L_gct_236.Support.constantMul a u ha)
  · exact Finset.mem_union_right _ (PEqualNP.Outside.L_gct_236.Support.constantMul b v hb)

theorem algebraic (u v : K[X]) (n : ℕ) (cap : (u.support ∪ v.support).card ≤ n)
    (e d s : Fin 3 → K) (x : K) (hx : x≠0)
    (nz : (∑i, C (s i) * (PEqualNP.Outside.L_gct_236.Binary.lin (e i) (d i) u v)^3)≠0) :
    rootMultiplicity x (∑i, C (s i) * (PEqualNP.Outside.L_gct_236.Binary.lin (e i) (d i) u v)^3)≤3*(n-1) := by
  let a := ∑i,s i*(e i)^3
  let b := ∑i,3*s i*(e i)^2*d i
  let c := ∑i,3*s i*e i*(d i)^2
  let z := ∑i,s i*(d i)^3
  have ex : (∑i,C (s i)*(PEqualNP.Outside.L_gct_236.Binary.lin (e i) (d i) u v)^3) =
      C a*u^3+C b*u^2*v+C c*u*v^2+C z*v^3 := by
    have three : (C (3:K) : K[X])=3 := Polynomial.C_eq_natCast 3
    simp [a,b,c,z,Fin.sum_univ_three,PEqualNP.Outside.L_gct_236.Binary.lin,three]
    ring
  obtain ⟨a₁,b₁,a₂,b₂,a₃,b₃,h⟩ := PEqualNP.Outside.L_gct_236.Binary.cubic a b c z u v
  rw [ex,h] at nz ⊢
  let l1 := PEqualNP.Outside.L_gct_236.Binary.lin a₁ b₁ u v
  let l2 := PEqualNP.Outside.L_gct_236.Binary.lin a₂ b₂ u v
  let l3 := PEqualNP.Outside.L_gct_236.Binary.lin a₃ b₃ u v
  change l1*l2*l3≠0 at nz
  have h12 := left_ne_zero_of_mul nz
  have first := PEqualNP.Outside.L_gct_236.Sparse.bound x hx l1 (left_ne_zero_of_mul h12)
  have second := PEqualNP.Outside.L_gct_236.Sparse.bound x hx l2 (right_ne_zero_of_mul h12)
  have third := PEqualNP.Outside.L_gct_236.Sparse.bound x hx l3 (right_ne_zero_of_mul nz)
  have b1 : l1.support.card≤n := (Finset.card_le_card (supportLin _ _ u v)).trans cap
  have b2 : l2.support.card≤n := (Finset.card_le_card (supportLin _ _ u v)).trans cap
  have b3 : l3.support.card≤n := (Finset.card_le_card (supportLin _ _ u v)).trans cap
  change rootMultiplicity x (l1*l2*l3)≤3*(n-1)
  rw [rootMultiplicity_mul nz,rootMultiplicity_mul h12]
  omega

theorem real (s : Fin 3 → ℝ) (g : Fin 3 → ℝ[X]) (x : ℝ) (hx : 0<x)
    (nz : (∑i, C (s i)*g i^3)≠0)
    (u v : ℝ[X]) (n : ℕ) (cap : (u.support ∪ v.support).card ≤ n)
    (a b : Fin 3 → ℝ) (sp : ∀i,g i=C (a i)*u+C (b i)*v) :
    rootMultiplicity x (∑i,C (s i)*g i^3)≤3*(n-1) := by
  let h := Complex.ofRealHom
  let P : ℝ[X] := ∑ i,C (s i)*g i^3
  let U := u.map h
  let V := v.map h
  have ms (f : ℝ[X]) : (f.map h).support ⊆ f.support := by
    intro j hj
    apply Polynomial.mem_support_iff.mpr
    intro z
    have n := Polynomial.mem_support_iff.mp hj
    rw [coeff_map,z,map_zero] at n
    exact n rfl
  have keep : P.map h≠0 := by
    intro z
    apply nz
    change P=0
    ext j
    have v := congrArg (fun f : ℂ[X] => f.coeff j) z
    simpa [h,coeff_map] using v
  have eqn : P.map h=∑i,C (h (s i))*(PEqualNP.Outside.L_gct_236.Binary.lin (h (a i)) (h (b i)) U V)^3 := by
    simp [P,U,V,sp,PEqualNP.Outside.L_gct_236.Binary.lin,Fin.sum_univ_three]
  have uv : U.support ∪ V.support ⊆ u.support ∪ v.support :=
    Finset.union_subset_union (ms u) (ms v)
  have bound := algebraic U V n ((Finset.card_le_card uv).trans cap) (fun i => h (a i)) (fun i => h (b i)) (fun i => h (s i))
    (h x) (by change (x:ℂ)≠0; exact_mod_cast hx.ne') (eqn ▸ keep)
  rw [←eqn] at bound
  have lift : rootMultiplicity x P ≤ rootMultiplicity (h x) (P.map h) := by
    apply (le_rootMultiplicity_iff keep).2
    obtain ⟨q,eq⟩ := pow_rootMultiplicity_dvd P x
    refine ⟨q.map h,?_⟩
    simpa using congrArg (fun f : ℝ[X] => f.map h) eq
  exact lift.trans bound
theorem unionFour (a b : ℝ) (p q : ℝ[X]) (tz : a≠0) (tone : b≠0)
    (ps : p.support.card≤3) (qs : q.support.card≤3) (hs : (C a*p+C b*q).support.card≤3) :
    (p.support ∪ q.support).card≤4 := by
  classical
  let A := p.support
  let B := q.support
  have sub : (A∪B)\(A∩B) ⊆ (C a*p+C b*q).support := by
    intro j hj
    obtain ⟨hu,hi⟩ := Finset.mem_sdiff.mp hj
    apply Polynomial.mem_support_iff.mpr
    change (C a*p+C b*q).coeff j≠0
    rw [coeff_add,coeff_C_mul,coeff_C_mul]
    rcases Finset.mem_union.mp hu with hp|hq
    · have hn : j∉B := fun h => hi (Finset.mem_inter.mpr ⟨hp,h⟩)
      have v : q.coeff j=0 := by by_contra h; exact hn (Polynomial.mem_support_iff.mpr h)
      simpa [v] using mul_ne_zero tz (Polynomial.mem_support_iff.mp hp)
    · have hn : j∉A := fun h => hi (Finset.mem_inter.mpr ⟨h,hq⟩)
      have v : p.coeff j=0 := by by_contra h; exact hn (Polynomial.mem_support_iff.mpr h)
      simpa [v] using mul_ne_zero tone (Polynomial.mem_support_iff.mp hq)
  have inc : A∩B ⊆ A∪B := by intro j hj; exact Finset.mem_union_left _ (Finset.mem_inter.mp hj).1
  have cap := (Finset.card_le_card sub).trans hs
  have cnt := Finset.card_sdiff_add_card_eq_card inc
  have sum := Finset.card_union_add_card_inter A B
  change A.card≤3 at ps
  change B.card≤3 at qs
  change (A∪B).card≤4
  omega

theorem dependentThree (s : Fin 3 → ℝ) (g : Fin 3 → ℝ[X]) (x : ℝ) (hx : 0<x)
    (nz : (∑i, C (s i)*g i^3)≠0) (u v : ℝ[X]) (su : u.support.card≤3) (sv : v.support.card≤3)
    (a b : Fin 3 → ℝ) (sp : ∀i,g i=C (a i)*u+C (b i)*v)
    (j : Fin 3) (aj : a j≠0) (bj : b j≠0) (sj : (g j).support.card≤3) :
    rootMultiplicity x (∑i,C (s i)*g i^3)≤9 := by
  have cap := unionFour (a j) (b j) u v aj bj su sv (sp j ▸ sj)
  exact real s g x hx nz u v 4 cap a b sp

end PEqualNP.Outside.L_gct_236.Pencil
