import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_33605.Reverse
variable {I : Type*} [Fintype I]

def Valid (A : Matrix I I Bool) (p : Equiv.Perm I) := ∀ j, A (p j) j = true
def Paired (A : Matrix I I Bool) (g : Equiv.Perm (I ⊕ I)) := Function.Involutive g ∧
  ∀ j, ∃ i, g (.inl j) = .inr i ∧ A i j = true

def swing (p : Equiv.Perm I) : I ⊕ I → I ⊕ I
  | .inl j => .inr (p j)
  | .inr i => .inl (p.symm i)

theorem swing_swing (p : Equiv.Perm I) : Function.Involutive (swing p) := by
  intro u
  cases u <;> simp [swing]
def doubled (p : Equiv.Perm I) : Equiv.Perm (I ⊕ I) :=
  ⟨swing p,swing p,swing_swing p,swing_swing p⟩
theorem doubled_paired (A : Matrix I I Bool) (p : Equiv.Perm I) (h : Valid A p) :
    Paired A (doubled p) := ⟨swing_swing p,fun j=>⟨p j,rfl,h j⟩⟩

noncomputable def pairingEquiv (A : Matrix I I Bool) :
    {p : Equiv.Perm I // Valid A p} ≃ {g : Equiv.Perm (I ⊕ I) // Paired A g} := by
  classical
  apply Equiv.ofBijective (fun p=>⟨doubled p.val,doubled_paired A p.val p.property⟩)
  constructor
  · intro p q eq
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have e:=congrArg (fun w : {g : Equiv.Perm (I ⊕ I) // Paired A g} => w.val (.inl x)) eq
    exact Sum.inr.inj e
  · rintro ⟨g,inv,good⟩
    have candidates := good
    choose image im_eq ok using candidates
    have inj : Function.Injective image := by
      intro i j eq
      have same : (Sum.inl i : I ⊕ I)=Sum.inl j := by
        apply g.injective
        rw [im_eq i,im_eq j,eq]
      exact Sum.inl.inj same
    let p : Equiv.Perm I := Equiv.ofBijective image ⟨inj,Finite.surjective_of_injective inj⟩
    have ep (i : I) : p i = image i := rfl
    refine ⟨⟨p,fun j=>by rw [ep];exact ok j⟩,Subtype.ext ?_⟩
    apply Equiv.ext
    intro u
    cases u with
    | inl j => exact (im_eq j).symm
    | inr i =>
      have im : g (.inl (p.symm i)) = .inr i := (im_eq _).trans (congrArg Sum.inr (show image (p.symm i)=i from p.apply_symm_apply i))
      exact (inv (.inl (p.symm i))).symm.trans (congrArg g im)

def indicator (A : Matrix I I Bool) : Matrix I I Nat := fun i j=>if A i j then 1 else 0
theorem count_valid [DecidableEq I] (A : Matrix I I Bool) :
    Nat.card {p : Equiv.Perm I // Valid A p} = (indicator A).permanent := by
  classical
  unfold Matrix.permanent
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : Valid A p
  · have allA : ∀ j,A (p j) j=true := h
    simp [h,indicator,allA]
  · have bad : ∃ j, A (p j) j = false := by
      unfold Valid at h
      push_neg at h
      obtain ⟨j,hj⟩:=h
      exact ⟨j,by cases e:A (p j) j <;> simp_all⟩
    obtain ⟨j,hj⟩:=bad
    rw [if_neg h]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [indicator,hj]
theorem count_paired [DecidableEq I] (A : Matrix I I Bool) :
    Nat.card {g : Equiv.Perm (I ⊕ I) // Paired A g} = (indicator A).permanent :=
  (Nat.card_congr (pairingEquiv A)).symm.trans (count_valid A)
end PEqualNP.Outside.L_meta_33605.Reverse
namespace PEqualNP.Outside.L_meta_33605.Reverse
abbrev V (k : ℕ) := Fin (k+k)
def L {k} (j : Fin k) : V k := finSumFinEquiv (Sum.inl j)
def R {k} (i : Fin k) : V k := finSumFinEquiv (Sum.inr i)
theorem left_right {k} (j i : Fin k) : L j < R i := by
  change j.val < k+i.val
  omega
@[simp] theorem left_ne_right {k} (j i : Fin k) : L j ≠ R i := (left_right j i).ne
@[simp] theorem right_ne_left {k} (i j : Fin k) : R i ≠ L j := (left_ne_right j i).symm
@[simp] theorem left_eq {k} (j j' : Fin k) : L j = L j' ↔ j=j' := by
  simp [L]
@[simp] theorem right_eq {k} (i i' : Fin k) : R i = R i' ↔ i=i' := by
  simp [R]
theorem vertex {k} (u : V k) : (∃ j, u=L j) ∨ ∃ i, u=R i := by
  obtain ⟨x,h⟩ := (finSumFinEquiv : (Fin k ⊕ Fin k) ≃ V k).surjective u
  cases x with
  | inl j => exact Or.inl ⟨j,h.symm⟩
  | inr i => exact Or.inr ⟨i,h.symm⟩

def rows {k : ℕ} : Finset (V k) := Finset.univ.image L
def cols {k : ℕ} : Finset (V k) := Finset.univ.image R
def window {k} (j : Fin k) := insert (L j) cols
def ban {k} (A : Matrix (Fin k) (Fin k) Bool) (j : Fin k) :=
  insert (L j) ((Finset.univ.filter (fun i=>A i j=false)).image R)
def positives (k : ℕ) := (List.finRange k).map window
def negatives {k} (A : Matrix (Fin k) (Fin k) Bool) : List (Finset (V k) × Finset (V k)) :=
  (rows,∅)::(cols,∅)::(List.finRange k).map (fun j=>(ban A j,∅))
@[simp] theorem mem_Lrows {k} (j : Fin k) : L j∈rows := by simp [rows]
@[simp] theorem not_Rrows {k} (i : Fin k) : R i∉rows := by simp [rows]
@[simp] theorem mem_Rcols {k} (i : Fin k) : R i∈cols := by simp [cols]
@[simp] theorem not_Lcols {k} (j : Fin k) : L j∉cols := by simp [cols]
@[simp] theorem mem_Lwin {k} (j v : Fin k) : L v∈window j ↔ v=j := by simp [window]
@[simp] theorem mem_Rwin {k} (j i : Fin k) : R i∈window j := by simp [window]
@[simp] theorem mem_Lban {k} (A : Matrix (Fin k) (Fin k) Bool) (j v : Fin k) :
    L v∈ban A j ↔ v=j := by simp [ban]
@[simp] theorem mem_Rban {k} (A : Matrix (Fin k) (Fin k) Bool) (j i : Fin k) :
    R i∈ban A j ↔ A i j=false := by simp [ban]

@[simp] theorem pair_subset {k : ℕ} (u v : V k) (B : Finset (V k)) :
    ({u,v} : Finset (V k))⊆B ↔ u∈B ∧ v∈B := by
  simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
def admitted {k} (A : Matrix (Fin k) (Fin k) Bool) (u v : V k) : Prop :=
  u<v ∧ ∀ z∈negatives A, ¬({u,v}:Finset (V k))⊆z.1 ∧ ¬({u,v}:Finset (V k))⊆z.2
theorem admitted_iff {k} (A : Matrix (Fin k) (Fin k) Bool) (u v : V k) :
    admitted A u v ↔ ∃ j i, u=L j ∧ v=R i ∧ A i j=true := by
  constructor
  · rintro ⟨lt,ok⟩
    rcases vertex u with ⟨j,rfl⟩ | ⟨i,rfl⟩
    · rcases vertex v with ⟨j',rfl⟩ | ⟨i,rfl⟩
      · exact False.elim ((ok (rows,∅) (by simp [negatives])).1 (by simp))
      · refine ⟨j,i,rfl,rfl,?_⟩
        cases e:A i j with
        | true => rfl
        | false =>
          have hz : (ban A j,∅)∈negatives A := by simp [negatives,List.mem_map]
          exact False.elim ((ok _ hz).1 (by simp [e]))
    · rcases vertex v with ⟨j,rfl⟩ | ⟨i',rfl⟩
      · exact False.elim ((left_right j i).asymm lt)
      · exact False.elim ((ok (cols,∅) (by simp [negatives])).1 (by simp))
  · rintro ⟨j,i,rfl,rfl,edge⟩
    refine ⟨left_right j i,?_⟩
    intro z hz
    simp only [negatives,List.mem_cons,List.mem_map] at hz
    rcases hz with rfl | rfl | ⟨j',_,rfl⟩
    · simp
    · simp
    · by_cases eq : j=j'
      · subst j';simp [edge]
      · simp [eq]

theorem same_row {k} (A : Matrix (Fin k) (Fin k) Bool) (Q : Finset (V k)) (hQ : Q∈positives k)
    (u v w z : V k) (e : admitted A u v) (f : admitted A w z)
    (he : ({u,v}:Finset (V k))⊆Q) (hf : ({w,z}:Finset (V k))⊆Q) :
    ¬Disjoint ({u,v}:Finset (V k)) {w,z} := by
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hQ
  obtain ⟨i,t,rfl,rfl,_⟩:=(admitted_iff A u v).mp e
  obtain ⟨i',t',rfl,rfl,_⟩:=(admitted_iff A w z).mp f
  have eq : i=j := (mem_Lwin j i).mp (he (by simp))
  have eq' : i'=j := (mem_Lwin j i').mp (hf (by simp))
  subst i;subst i'
  exact fun d=>Finset.disjoint_left.mp d (show L j∈({L j,R t}:Finset (V k)) by simp) (show L j∈({L j,R t'}:Finset (V k)) by simp)
theorem residual_color {k} (A : Matrix (Fin k) (Fin k) Bool) (u v : V k) (e : admitted A u v) :
    decide (u∈cols)≠decide (v∈cols) := by
  obtain ⟨i,j,rfl,rfl,_⟩:=(admitted_iff A u v).mp e
  simp
theorem number_banks {k} (A : Matrix (Fin k) (Fin k) Bool) :
    (positives k).length=k ∧ (negatives A).length=k+2 := by simp [positives,negatives]
end PEqualNP.Outside.L_meta_33605.Reverse
namespace PEqualNP.Outside.L_meta_33605_aux.Core
private def pairEnds {n : ℕ} (e : Fin n × Fin n) : Finset (Fin n) := {e.1,e.2}

private def edgesOf {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e => e.1 < e.2 ∧ p e.1 = e.2)


end PEqualNP.Outside.L_meta_33605_aux.Core
namespace PEqualNP.Outside.L_meta_33605.Reverse
def physical {k : ℕ} (p : Equiv.Perm (Fin k)) : Equiv.Perm (V k) :=
  (Equiv.equivCongr finSumFinEquiv finSumFinEquiv) (doubled p)
@[simp] theorem physical_L {k} (p : Equiv.Perm (Fin k)) (j : Fin k) : physical p (L j) = R (p j) := by
  change finSumFinEquiv ((doubled p) (finSumFinEquiv.symm (finSumFinEquiv _)))=_
  rw [Equiv.symm_apply_apply]
  rfl
@[simp] theorem physical_R {k} (p : Equiv.Perm (Fin k)) (i : Fin k) : physical p (R i) = L (p.symm i) := by
  change finSumFinEquiv ((doubled p) (finSumFinEquiv.symm (finSumFinEquiv _)))=_
  rw [Equiv.symm_apply_apply]
  rfl
theorem physical_inv {k} (p : Equiv.Perm (Fin k)) : Function.Involutive (physical p) := by
  intro u
  rcases vertex u with ⟨j,rfl⟩ | ⟨i,rfl⟩ <;> simp
theorem physical_inj {k} : Function.Injective (@physical k) := by
  intro p q eq
  apply Equiv.ext
  intro j
  have h:=congrArg (fun z : Equiv.Perm (V k)=>z (L j)) eq
  simpa using h
noncomputable def arcs {k} (A : Matrix (Fin k) (Fin k) Bool) : Finset (V k × V k) := by
  classical
  exact Finset.univ.filter (fun e=>admitted A e.1 e.2)
end PEqualNP.Outside.L_meta_33605.Reverse

namespace PEqualNP.Outside.L_meta_33605_aux.Core
open PEqualNP.Outside.L_meta_33605.Reverse
open scoped Classical
private def covers {k} (p : Equiv.Perm (V k)) :=
    ∀ Q∈positives k, ∃ e∈edgesOf p, pairEnds e ⊆ Q
private theorem onto_left {k} (A : Matrix (Fin k) (Fin k) Bool) (p : Equiv.Perm (V k))
    (cover : covers p) (inside : edgesOf p ⊆ arcs A) :
    ∀ j, ∃ i, p (L j)=R i ∧ A i j=true := by
  intro j
  have has : window j ∈ positives k := List.mem_map.mpr ⟨j,by simp,rfl⟩
  obtain ⟨e,mem,sub⟩:=cover _ has
  obtain ⟨j',i,hj,hi,yes⟩:=(admitted_iff A e.1 e.2).mp ((Finset.mem_filter.mp (inside mem)).2)
  have he := sub (show e.1∈pairEnds e by simp [pairEnds,pair_subset])
  rw [hj] at he
  have ej := (mem_Lwin j j').mp he
  subst j'
  have move := (Finset.mem_filter.mp mem).2.2
  rw [hj,hi] at move
  exact ⟨i,move,yes⟩

private theorem hit_edges {k} (p : Equiv.Perm (Fin k)) :
    edgesOf (physical p) = Finset.univ.image (fun j=>(L j,R (p j))) := by
  classical
  ext e
  constructor
  · intro h
    obtain ⟨lt,move⟩:=(Finset.mem_filter.mp h).2
    rcases vertex e.1 with ⟨j,hj⟩ | ⟨i,hi⟩
    · rw [hj,physical_L] at move
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,Prod.ext hj.symm move⟩
    · rw [hi,physical_R] at move
      rw [hi,←move] at lt
      exact False.elim ((left_right (p.symm i) i).asymm lt)
  · intro h
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,left_right _ _,physical_L _ _⟩
private theorem hit_size {k} (p : Equiv.Perm (Fin k)) : (edgesOf (physical p)).card=k := by
  rw [hit_edges,Finset.card_image_of_injective]
  · simp
  · intro a b eq
    exact (left_eq a b).mp (congrArg Prod.fst eq)
private theorem hit_covers {k} (p : Equiv.Perm (Fin k)) : covers (physical p) := by
  intro Q hQ
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hQ
  refine ⟨(L j,R (p j)),?_,?_⟩
  · rw [hit_edges]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  · simp [pairEnds,pair_subset]
private theorem hit_admitted {k} (A : Matrix (Fin k) (Fin k) Bool) (p : Equiv.Perm (Fin k)) (hp : Valid A p) :
    edgesOf (physical p) ⊆ arcs A := by
  rw [hit_edges]
  intro e he
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(admitted_iff A _ _).mpr ⟨j,p j,rfl,rfl,hp j⟩⟩
private theorem recover {k} (A : Matrix (Fin k) (Fin k) Bool) (g : Equiv.Perm (V k))
    (inv : Function.Involutive g) (cover : covers g) (inside : edgesOf g⊆arcs A) :
    ∃ p : Equiv.Perm (Fin k), Valid A p ∧ physical p=g := by
  classical
  choose img hm good using onto_left A g cover inside
  have inj : Function.Injective img := by
    intro i j eq
    apply (left_eq i j).mp
    apply g.injective
    rw [hm,hm,eq]
  let p : Equiv.Perm (Fin k) := Equiv.ofBijective img ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨p,good,?_⟩
  apply Equiv.ext
  intro v
  rcases vertex v with ⟨j,rfl⟩ | ⟨i,rfl⟩
  · exact (physical_L p j).trans (hm j).symm
  · have eq : g (L (p.symm i))=R i :=
      (hm _).trans (congrArg R (p.apply_symm_apply i))
    exact (physical_R p i).trans ((inv (L (p.symm i))).symm.trans (congrArg g eq))

private theorem empty_banks {k} (A : Matrix (Fin k) (Fin k) Bool) : ∀ z∈negatives A, Disjoint z.1 z.2 := by
  intro z hz
  simp only [negatives,List.mem_cons,List.mem_map] at hz
  rcases hz with rfl | rfl | ⟨j,_,rfl⟩ <;> simp
private def FitPerm {k} (A : Matrix (Fin k) (Fin k) Bool) (s : ℕ) (g : Equiv.Perm (V k)) :=
  Function.Involutive g ∧ covers g ∧ ((∀ z∈negatives A,Disjoint z.1 z.2) ∧ edgesOf g⊆arcs A) ∧ (edgesOf g).card=s
theorem matching_to_permanent {k} (A : Matrix (Fin k) (Fin k) Bool) (s : ℕ) :
    Nat.card (Subtype (FitPerm A s))=if s=k then (indicator A).permanent else 0 := by
  classical
  split
  next eq =>
    subst s
    rw [←count_valid A]
    symm
    apply Nat.card_congr
    apply Equiv.ofBijective (fun p=>⟨physical p.1,physical_inv p.1,hit_covers p.1,
      ⟨empty_banks A,hit_admitted A p.1 p.2⟩,hit_size p.1⟩)
    constructor
    · intro p q eq
      exact Subtype.ext (physical_inj (congrArg Subtype.val eq))
    · rintro ⟨g,inv,cover,⟨_,inside⟩,_⟩
      obtain ⟨p,ok,eq⟩:=recover A g inv cover inside
      exact ⟨⟨p,ok⟩,Subtype.ext eq⟩
  next ne =>
    haveI : IsEmpty (Subtype (FitPerm A s)) := by
      constructor
      rintro ⟨g,inv,cover,⟨_,inside⟩,card⟩
      obtain ⟨p,_,rfl⟩:=recover A g inv cover inside
      exact ne (card.symm.trans (hit_size p))
    simp
end PEqualNP.Outside.L_meta_33605_aux.Core
