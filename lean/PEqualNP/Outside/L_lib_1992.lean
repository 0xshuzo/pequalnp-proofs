import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_1992_aux

open Finset

abbrev I := Fin 4
abbrev J := Fin 5
abbrev T := J × J × J

def triples (j : J) : Finset T := univ.filter fun w =>
  w.1 ≠ j ∧ w.2.1 ≠ j ∧ w.2.2 ≠ j ∧
    w.1 ≠ w.2.1 ∧ w.1 ≠ w.2.2 ∧ w.2.1 ≠ w.2.2

def mom {n : Nat} (v : Fin n → ℂ) (k : Nat) := ∑ i, (v i)^k

noncomputable def support {n : Nat} (v : Fin n → ℂ) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => v i ≠ 0

def p3 (a : I → ℂ) := a 1 * a 2 * a 3

noncomputable def cof (a : I → ℂ) (v : J → ℂ) (j : J) : ℂ :=
  ((univ : Finset (I ↪ J)).filter (fun f => f 0 = j)).sum
    fun f => (univ.erase (0 : I)).prod fun i => a i * v (f i)

theorem reindex (a : I → ℂ) (v : J → ℂ) (j : J) :
    cof a v j = ∑ w ∈ triples j, p3 a * (v w.1 * v w.2.1 * v w.2.2) := by
  classical
  unfold cof
  apply Finset.sum_bij (fun (f : I ↪ J) _ => (f 1,f 2,f 3))
  · intro f hf
    have hj := (mem_filter.mp hf).2
    unfold triples
    apply mem_filter.mpr
    rw [← hj]
    exact ⟨mem_univ _, by simp⟩
  · intro f hf g hg eq
    apply Function.Embedding.ext
    intro i
    have hf0 := (mem_filter.mp hf).2
    have hg0 := (mem_filter.mp hg).2
    fin_cases i
    · exact hf0.trans hg0.symm
    · exact congrArg Prod.fst eq
    · exact congrArg (fun w : T => w.2.1) eq
    · exact congrArg (fun w : T => w.2.2) eq
  · rintro ⟨x,y,z⟩ hw
    obtain ⟨hx,hy,hz,hxy,hxz,hyz⟩ := (mem_filter.mp hw).2
    let f : I ↪ J := ⟨![j,x,y,z], by
      intro i k hik
      fin_cases i <;> fin_cases k <;> simp_all⟩
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  · intro f _
    have es : (univ : Finset I).erase 0 = {1,2,3} := by decide
    rw [es]
    simp [p3]
    <;> ring

theorem momentProd (a : I → ℂ) (v : J → ℂ) (k : Nat) :
    (∑ i, ∑ j, (a i * v j)^k) = mom a k * mom v k := by
  simp [mom,mul_pow,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem cubicA (a : I → ℂ) (h0 : a 0 = 0) (hs : ∑ i, a i = 0) :
    mom a 3 = 3*p3 a := by
  simp [Fin.sum_univ_succ,h0] at hs
  simp [mom,p3,Fin.sum_univ_succ,h0]
  linear_combination (a 1^2 + a 2^2 + a 3^2 - a 1*a 2 - a 1*a 3 - a 2*a 3) * hs

theorem sparse {n : Nat} (v : Fin n → ℂ) (hs : (support v).card = 2) (hz : ∑ i, v i = 0) :
    mom v 2 ≠ 0 ∧ mom v 3 = 0 := by
  classical
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp hs
  have vx : v x ≠ 0 := by
    have h : x ∈ support v := he ▸ mem_insert_self _ _
    exact (mem_filter.mp h).2
  have vy : v y = -v x := by
    have h : (∑ i ∈ support v, v i) = ∑ i, v i := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      simpa [support] using hi
    rw [he,sum_insert (by simpa using hxy),sum_singleton,hz] at h
    linear_combination h
  have m (k : Nat) (hk : k ≠ 0) : mom v k = v x^k + v y^k := by
    unfold mom
    have h : (∑ i ∈ support v, v i^k) = ∑ i, v i^k := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      have h0 : v i = 0 := by simpa [support] using hi
      simp [h0,hk]
    rw [← h,he,sum_insert (by simpa using hxy),sum_singleton]
  rw [m 2 (by decide),m 3 (by decide),vy]
  constructor
  · intro e
    have h : (2:ℂ) * v x^2 = 0 := by linear_combination e
    exact vx (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp ((mul_eq_zero.mp h).resolve_left (by norm_num)))
  · ring

theorem sparseA (a : I → ℂ) (hn : a ≠ 0) (h0 : a 0 = 0)
    (hs : ∑ i, a i = 0) (hp : p3 a = 0) : (support a).card = 2 := by
  classical
  have ha : a 1 ≠ 0 ∨ a 2 ≠ 0 ∨ a 3 ≠ 0 := by
    by_contra! h
    apply hn
    funext i
    fin_cases i <;> simp_all
  have uni : (univ : Finset I) = {0,1,2,3} := by decide
  simp [p3] at hp
  simp [Fin.sum_univ_succ,h0] at hs
  by_cases h1 : a 1 = 0 <;> by_cases h2 : a 2 = 0 <;> by_cases h3 : a 3 = 0 <;>
    simp_all [support,uni,Finset.filter_insert,Finset.filter_singleton]

theorem fromSquare (v : J → ℂ) (hn : v ≠ 0)
    (rel : ∀ j, v j * mom v 2 = 2*(v j)^3) : (support v).card = 2 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  have hh (j : J) (hj : v j ≠ 0) : mom v 2 = 2*(v j)^2 := by
    apply mul_left_cancel₀ hj
    linear_combination rel j
  have same (j : J) (hj : v j ≠ 0) : (v j)^2 = (v i)^2 := by
    linear_combination (hh i hi - hh j hj)/2
  have hsum : mom v 2 = ((support v).card : ℂ)*(v i)^2 := by
    calc
      mom v 2 = ∑ j ∈ support v, (v j)^2 := by
        symm
        apply sum_subset (subset_univ _)
        intro j _ hj
        have h0 : v j = 0 := by simpa [support] using hj
        simp [h0]
      _ = ∑ _j ∈ support v, (v i)^2 := sum_congr rfl fun j hj => same j (mem_filter.mp hj).2
      _ = _ := by simp
  have hcast : ((support v).card : ℂ) = 2 :=
    mul_right_cancel₀ (pow_ne_zero 2 hi) (hsum.symm.trans (hh i hi))
  exact_mod_cast hcast

def codes0 : List T := [(1,2,3), (1,2,4), (1,3,2), (1,3,4), (1,4,2), (1,4,3), (2,1,3), (2,1,4), (2,3,1), (2,3,4), (2,4,1), (2,4,3), (3,1,2), (3,1,4), (3,2,1), (3,2,4), (3,4,1), (3,4,2), (4,1,2), (4,1,3), (4,2,1), (4,2,3), (4,3,1), (4,3,2)]

theorem expand0 (a : I → ℂ) (v : J → ℂ) (hs : ∑ j, v j = 0) :
    cof a v 0 = p3 a * (2*mom v 3+3*v 0*mom v 2-6*(v 0)^3) := by
  have ce : triples 0 = codes0.toFinset := by decide
  have nd : codes0.Nodup := by decide
  have last : v 4 = -(v 0+v 1+v 2+v 3) := by
    simp [Fin.sum_univ_succ] at hs
    linear_combination hs
  rw [reindex,ce,List.sum_toFinset _ nd]
  simp [codes0,mom,Fin.sum_univ_succ]
  rw [last]
  ring

def codes1 : List T := [(0,2,3), (0,2,4), (0,3,2), (0,3,4), (0,4,2), (0,4,3), (2,0,3), (2,0,4), (2,3,0), (2,3,4), (2,4,0), (2,4,3), (3,0,2), (3,0,4), (3,2,0), (3,2,4), (3,4,0), (3,4,2), (4,0,2), (4,0,3), (4,2,0), (4,2,3), (4,3,0), (4,3,2)]

theorem expand1 (a : I → ℂ) (v : J → ℂ) (hs : ∑ j, v j = 0) :
    cof a v 1 = p3 a * (2*mom v 3+3*v 1*mom v 2-6*(v 1)^3) := by
  have ce : triples 1 = codes1.toFinset := by decide
  have nd : codes1.Nodup := by decide
  have last : v 4 = -(v 0+v 1+v 2+v 3) := by
    simp [Fin.sum_univ_succ] at hs
    linear_combination hs
  rw [reindex,ce,List.sum_toFinset _ nd]
  simp [codes1,mom,Fin.sum_univ_succ]
  rw [last]
  ring

def codes2 : List T := [(0,1,3), (0,1,4), (0,3,1), (0,3,4), (0,4,1), (0,4,3), (1,0,3), (1,0,4), (1,3,0), (1,3,4), (1,4,0), (1,4,3), (3,0,1), (3,0,4), (3,1,0), (3,1,4), (3,4,0), (3,4,1), (4,0,1), (4,0,3), (4,1,0), (4,1,3), (4,3,0), (4,3,1)]

theorem expand2 (a : I → ℂ) (v : J → ℂ) (hs : ∑ j, v j = 0) :
    cof a v 2 = p3 a * (2*mom v 3+3*v 2*mom v 2-6*(v 2)^3) := by
  have ce : triples 2 = codes2.toFinset := by decide
  have nd : codes2.Nodup := by decide
  have last : v 4 = -(v 0+v 1+v 2+v 3) := by
    simp [Fin.sum_univ_succ] at hs
    linear_combination hs
  rw [reindex,ce,List.sum_toFinset _ nd]
  simp [codes2,mom,Fin.sum_univ_succ]
  rw [last]
  ring

def codes3 : List T := [(0,1,2), (0,1,4), (0,2,1), (0,2,4), (0,4,1), (0,4,2), (1,0,2), (1,0,4), (1,2,0), (1,2,4), (1,4,0), (1,4,2), (2,0,1), (2,0,4), (2,1,0), (2,1,4), (2,4,0), (2,4,1), (4,0,1), (4,0,2), (4,1,0), (4,1,2), (4,2,0), (4,2,1)]

theorem expand3 (a : I → ℂ) (v : J → ℂ) (hs : ∑ j, v j = 0) :
    cof a v 3 = p3 a * (2*mom v 3+3*v 3*mom v 2-6*(v 3)^3) := by
  have ce : triples 3 = codes3.toFinset := by decide
  have nd : codes3.Nodup := by decide
  have last : v 4 = -(v 0+v 1+v 2+v 3) := by
    simp [Fin.sum_univ_succ] at hs
    linear_combination hs
  rw [reindex,ce,List.sum_toFinset _ nd]
  simp [codes3,mom,Fin.sum_univ_succ]
  rw [last]
  ring

def codes4 : List T := [(0,1,2), (0,1,3), (0,2,1), (0,2,3), (0,3,1), (0,3,2), (1,0,2), (1,0,3), (1,2,0), (1,2,3), (1,3,0), (1,3,2), (2,0,1), (2,0,3), (2,1,0), (2,1,3), (2,3,0), (2,3,1), (3,0,1), (3,0,2), (3,1,0), (3,1,2), (3,2,0), (3,2,1)]

theorem expand4 (a : I → ℂ) (v : J → ℂ) (hs : ∑ j, v j = 0) :
    cof a v 4 = p3 a * (2*mom v 3+3*v 4*mom v 2-6*(v 4)^3) := by
  have ce : triples 4 = codes4.toFinset := by decide
  have nd : codes4.Nodup := by decide
  have last : v 4 = -(v 0+v 1+v 2+v 3) := by
    simp [Fin.sum_univ_succ] at hs
    linear_combination hs
  rw [reindex,ce,List.sum_toFinset _ nd]
  simp [codes4,mom,Fin.sum_univ_succ]
  rw [last]
  ring

theorem formula (a : I → ℂ) (v : J → ℂ) (hs : ∑ j, v j = 0) (j : J) :
    cof a v j = p3 a * (2*mom v 3+3*v j*mom v 2-6*(v j)^3) := by
  fin_cases j
  · exact expand0 a v hs
  · exact expand1 a v hs
  · exact expand2 a v hs
  · exact expand3 a v hs
  · exact expand4 a v hs

theorem flat (a : I → ℂ) (v : J → ℂ) (hs : ∑ j, v j = 0)
    (hp : p3 a ≠ 0) (hm : mom v 3 = 0) (hc : ∀ j k, cof a v j = cof a v k) :
    ∀ j, v j * mom v 2 = 2*(v j)^3 := by
  let f := fun j : J => 3*v j*mom v 2-6*(v j)^3
  have he j k : f j = f k := by
    have h := hc j k
    rw [formula a v hs j,formula a v hs k,hm] at h
    simpa [f] using mul_left_cancel₀ hp h
  have sum : (∑ j, f j) = 0 := by
    simp only [f,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,hs,mul_zero,zero_mul]
    change 0 - 6 * mom v 3 = 0
    rw [hm]
    ring
  intro j
  have same : (∑ i : J, f i) = ∑ _i : J, f j := sum_congr rfl fun i _ => he i j
  rw [sum] at same
  simp [f] at same
  linear_combination -same / 15

theorem sparseCof (a : I → ℂ) (v : J → ℂ) (hn : (support v).card = 2) (j : J) :
    cof a v j = 0 := by
  classical
  obtain ⟨x,y,xy,he⟩ := card_eq_two.mp hn
  rw [reindex]
  apply Finset.sum_eq_zero
  rintro ⟨b,c,d⟩ hw
  obtain ⟨_,_,_,bc,bd,cd⟩ := (mem_filter.mp hw).2
  have h (k : J) (nz : v k ≠ 0) : k = x ∨ k = y := by
    have hk : k ∈ support v := mem_filter.mpr ⟨mem_univ _,nz⟩
    simpa [he] using hk
  by_cases hb : v b = 0
  · simp [hb]
  by_cases hc : v c = 0
  · simp [hc]
  by_cases hd : v d = 0
  · simp [hd]
  rcases h b hb with rfl | rfl <;> rcases h c hc with rfl | rfl <;> rcases h d hd with rfl | rfl <;> simp_all

theorem result (a : I → ℂ) (v : J → ℂ) (na : a ≠ 0) (nv : v ≠ 0)
    (h0 : a 0 = 0) (sa : ∑ i, a i = 0) (sv : ∑ j, v j = 0) :
    (mom a 2 * mom v 2 = 0 ∧ mom a 3 * mom v 3 = 0 ∧ (∀ j k, cof a v j = cof a v k)) ↔
      ((support a).card = 2 ∧ mom v 2 = 0) ∨ ((support v).card = 2 ∧ mom a 2 = 0) := by
  have prod := cubicA a h0 sa
  constructor
  · rintro ⟨h2,h3,eq⟩
    by_cases zero : p3 a = 0
    · have s := sparseA a na h0 sa zero
      exact Or.inl ⟨s,(mul_eq_zero.mp h2).resolve_left (sparse a s sa).1⟩
    · have ca : mom a 3 ≠ 0 := by rw [prod]; exact mul_ne_zero (by norm_num) zero
      have cv := (mul_eq_zero.mp h3).resolve_left ca
      have s := fromSquare v nv (flat a v sv zero cv eq)
      exact Or.inr ⟨s,(mul_eq_zero.mp h2).resolve_right (sparse v s sv).1⟩
  · rintro (⟨s,hv⟩ | ⟨s,ha⟩)
    · have h := (sparse a s sa).2
      have z : p3 a = 0 := (mul_eq_zero.mp (prod.symm.trans h)).resolve_left (by norm_num)
      exact ⟨by rw [hv,mul_zero],by rw [h,zero_mul], fun j k => by simp [formula a v sv,z]⟩
    · exact ⟨by rw [ha,zero_mul],by rw [(sparse v s sv).2,mul_zero],
        fun j k => (sparseCof a v s j).trans (sparseCof a v s k).symm⟩

end PEqualNP.Outside.L_lib_1992_aux

open PEqualNP.Outside.L_lib_1992_aux

theorem PEqualNP.Outside.L_lib_1992 : (
∀ (a : Fin 4 → ℂ) (v : Fin 5 → ℂ),
  a ≠ 0 → v ≠ 0 → a 0 = 0 → (∑ i, a i) = 0 → (∑ j, v j) = 0 →
  let X := fun (i : Fin 4) (j : Fin 5) => a i * v j
  let C := fun (j : Fin 5) =>
    ((Finset.univ : Finset (Fin 4 ↪ Fin 5)).filter (fun f => f 0 = j)).sum
      (fun f => (Finset.univ.erase (0 : Fin 4)).prod (fun i => X i (f i)))
  ((∑ i, ∑ j, (X i j)^2) = 0 ∧ (∑ i, ∑ j, (X i j)^3) = 0 ∧
    (∀ j k, C j = C k)) ↔
    (((Finset.univ : Finset (Fin 4)).filter (fun i => a i ≠ 0)).card = 2 ∧
      (∑ j, (v j)^2) = 0) ∨
    (((Finset.univ : Finset (Fin 5)).filter (fun j => v j ≠ 0)).card = 2 ∧
      (∑ i, (a i)^2) = 0)
) := by
  classical
  intro a v na nv h0 sa sv
  dsimp only
  rw [momentProd a v 2,momentProd a v 3]
  exact result a v na nv h0 sa sv
