import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2797_aux

open Finset

abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev Quad (n : ℕ) := Fin 4 ↪ Fin n
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def canon {n : ℕ} (x y : Fin n) : Pair n := (min x y,max x y)
def pairs (n : ℕ) : Finset (Pair n) := univ.filter (fun x => x.1<x.2)

theorem canon_swap {n : ℕ} (x y : Fin n) : canon x y=canon y x := by
  simp [canon,min_comm,max_comm]

theorem canon_lt {n : ℕ} {x y : Fin n} (h : x<y) : canon x y=(x,y) := by
  simp [canon,min_eq_left h.le,max_eq_right h.le]

theorem canon_mem {n : ℕ} {x y : Fin n} (h : x≠y) : canon x y∈pairs n := by
  rcases lt_or_gt_of_ne h with h|h
  · simp [canon_lt h,pairs,h]
  · rw [canon_swap,canon_lt h]
    simp [pairs,h]

theorem canon_inj {n : ℕ} {x y a b : Fin n} (h : canon x y=canon a b) :
    (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  rcases le_total x y with hxy|hxy <;> rcases le_total a b with hab|hab
  · simp only [canon,min_eq_left hxy,max_eq_right hxy,min_eq_left hab,max_eq_right hab,
      Prod.mk.injEq] at h
    exact Or.inl h
  · simp only [canon,min_eq_left hxy,max_eq_right hxy,min_eq_right hab,max_eq_left hab,
      Prod.mk.injEq] at h
    exact Or.inr h
  · simp only [canon,min_eq_right hxy,max_eq_left hxy,min_eq_left hab,max_eq_right hab,
      Prod.mk.injEq] at h
    exact Or.inr ⟨h.2,h.1⟩
  · simp only [canon,min_eq_right hxy,max_eq_left hxy,min_eq_right hab,max_eq_left hab,
      Prod.mk.injEq] at h
    exact Or.inl ⟨h.2,h.1⟩

theorem pairs_count (n : ℕ) : 2*(pairs n).card+n=n*n := by
  classical
  let L := pairs n
  let R := (univ : Finset (Pair n)).filter (fun a => a.2<a.1)
  let D := (univ : Finset (Pair n)).filter (fun a => a.1=a.2)
  let swap : Pair n ↪ Pair n := (Equiv.prodComm (Fin n) (Fin n)).toEmbedding
  have er : L.map swap=R := by
    ext a
    constructor
    · intro ha
      obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
      simpa [swap,R] using (mem_filter.mp hb).2
    · intro ha
      have hb : a.2<a.1 := (mem_filter.mp ha).2
      exact mem_map.mpr ⟨(a.2,a.1),mem_filter.mpr ⟨mem_univ _,hb⟩,by cases a; rfl⟩
  let diag : Fin n ↪ Pair n := ⟨fun x => (x,x),fun _ _ e => congrArg Prod.fst e⟩
  have ed : univ.map diag=D := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,_,rfl⟩ := mem_map.mp ha
      exact mem_filter.mpr ⟨mem_univ _,rfl⟩
    · intro ha
      have he := (mem_filter.mp ha).2
      exact mem_map.mpr ⟨a.1,mem_univ _,Prod.ext rfl he⟩
  have hlr : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (not_lt_of_ge (mem_filter.mp ha).2.le) (mem_filter.mp hb).2
  have hld : Disjoint (L∪R) D := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have hd := (mem_filter.mp hb).2
    rcases mem_union.mp ha with hl|hr
    · exact (mem_filter.mp hl).2.ne hd
    · exact (mem_filter.mp hr).2.ne hd.symm
  have hu : (L∪R)∪D = univ := by
    ext a
    refine ⟨fun _ => mem_univ _,fun _ => ?_⟩
    rcases lt_trichotomy a.1 a.2 with hl|hd|hr
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hl⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hd⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hr⟩))
  have he := congrArg Finset.card hu
  rw [card_union_of_disjoint hld,card_union_of_disjoint hlr,← er,← ed,card_map,card_map] at he
  simp only [card_univ,Fintype.card_fin,Fintype.card_prod] at he
  change L.card+L.card+n=n*n at he
  change 2*L.card+n=n*n
  exact (by omega)

def away {n : ℕ} (B : Finset (Pair n)) (e : Pair n) :=
  B.filter (fun f => f.1≠e.1 ∧ f.1≠e.2 ∧ f.2≠e.1 ∧ f.2≠e.2)

theorem incident_le {n : ℕ} (B : Finset (Pair n)) (hB : B⊆pairs n) (v : Fin n) :
    (B.filter (fun p => p.1=v ∨ p.2=v)).card ≤ n := by
  let I := B.filter (fun p => p.1=v ∨ p.2=v)
  let other (x : Pair n) := if x.1=v then x.2 else x.1
  have hx (x : Pair n) (h : x∈I) : canon v (other x)=x := by
    have hl : x.1<x.2 := (mem_filter.mp (hB (mem_filter.mp h).1)).2
    by_cases he : x.1=v
    · change canon v (if x.1=v then x.2 else x.1) = x
      rw [ite_eq_left he,← he,canon_lt hl]
    · have h₂ := (mem_filter.mp h).2.resolve_left he
      change canon v (if x.1=v then x.2 else x.1) = x
      rw [ite_eq_right he,← h₂,canon_swap,canon_lt hl]
  have h := card_le_card_of_injOn (s := I) (t := (univ : Finset (Fin n))) other
    (fun _ _ => mem_univ _) (by
      intro x hx' y hy' he
      rw [← hx x hx',← hx y hy',he])
  simpa using h

theorem away_count {n : ℕ} (B : Finset (Pair n)) (hB : B⊆pairs n) (e : Pair n) :
    B.card ≤ (away B e).card+2*n := by
  let P (f : Pair n) := f.1≠e.1 ∧ f.1≠e.2 ∧ f.2≠e.1 ∧ f.2≠e.2
  let bad := B.filter (fun f => ¬P f)
  have hbd : bad.card ≤ 2*n := by
    let K₁ := B.filter (fun p => p.1=e.1 ∨ p.2=e.1)
    let K₂ := B.filter (fun p => p.1=e.2 ∨ p.2=e.2)
    have hs : bad⊆K₁∪K₂ := by
      intro f hf
      obtain ⟨hF,hP⟩ := mem_filter.mp hf
      apply mem_union.mpr
      by_cases ha : f.1=e.1 ∨ f.2=e.1
      · exact Or.inl (mem_filter.mpr ⟨hF,ha⟩)
      · exact Or.inr (mem_filter.mpr ⟨hF,by unfold P at hP; tauto⟩)
    have ha := (card_le_card hs).trans (card_union_le _ _)
    have h1 := incident_le B hB e.1
    have h2 := incident_le B hB e.2
    change K₁.card ≤ n at h1
    change K₂.card ≤ n at h2
    omega
  have hcount : (away B e).card+bad.card=B.card :=
    card_filter_add_card_filter_not (s := B) P
  omega

def quadFour {n : ℕ} (a b c d : Fin n)
    (h₀ : a≠b) (h₁ : a≠c) (h₂ : a≠d) (h₃ : b≠c) (h₄ : b≠d) (h₅ : c≠d) : Quad n :=
  ⟨![a,b,c,d],by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact False.elim (h₀ h)
      | exact False.elim (h₁ h)
      | exact False.elim (h₂ h)
      | exact False.elim (h₃ h)
      | exact False.elim (h₄ h)
      | exact False.elim (h₅ h)
      | exact False.elim (h₀ h.symm)
      | exact False.elim (h₁ h.symm)
      | exact False.elim (h₂ h.symm)
      | exact False.elim (h₃ h.symm)
      | exact False.elim (h₄ h.symm)
      | exact False.elim (h₅ h.symm)⟩

def orient {n : ℕ} (p : Pair n) (b : Bool) : Pair n :=
  if b then (p.2,p.1) else p

theorem orient_canon {n : ℕ} (p : Pair n) (hp : p.1<p.2) (b : Bool) :
    canon (orient p b).1 (orient p b).2=p := by
  cases b
  · exact canon_lt hp
  · exact (canon_swap _ _).trans (canon_lt hp)

theorem orient_inj {n : ℕ} (p : Pair n) (hp : p.1<p.2) :
    Function.Injective (fun b => (orient p b).1) := by
  intro a b h
  cases a <;> cases b <;> simp_all [orient,ne_of_lt hp,ne_of_gt hp]

def good {n : ℕ} (R B : Finset (Pair n)) (q : Quad n) : Prop :=
  canon (q 0) (q 1)∈R ∧ canon (q 2) (q 3)∈B

noncomputable def goodQuads {n : ℕ} (R B : Finset (Pair n)) : Finset (Quad n) := by
  classical exact univ.filter (good R B)

theorem card_good {n : ℕ} (R B : Finset (Pair n)) (hR : R⊆pairs n) (hB : B⊆pairs n) :
    4*R.card*(B.card-2*n) ≤ (goodQuads R B).card := by
  classical
  let D := R.sigma (fun e => (away B e) ×ˢ (univ : Finset (Bool×Bool)))
  have hD : 4*R.card*(B.card-2*n) ≤ D.card := by
    have ht := card_sigma R (fun e => (away B e) ×ˢ (univ : Finset (Bool×Bool)))
    change D.card = _ at ht
    rw [ht]
    calc
      _ = ∑ _ ∈ R, (B.card-2*n)*4 := by simp; ring
      _ ≤ _ := by
        apply sum_le_sum
        intro a _
        rw [card_product,card_univ,Fintype.card_prod,Fintype.card_bool]
        exact Nat.mul_le_mul_right _ (by have := away_count B hB a; omega)
  have spec (z : ↥D) :
      z.val.fst ∈ R ∧ z.val.snd.1∈B ∧ z.val.fst.1<z.val.fst.2 ∧ z.val.snd.1.1<z.val.snd.1.2 ∧
      (z.val.snd.1.1≠z.val.fst.1 ∧ z.val.snd.1.1≠z.val.fst.2 ∧
       z.val.snd.1.2≠z.val.fst.1 ∧ z.val.snd.1.2≠z.val.fst.2) := by
    obtain ⟨he,hf⟩ := mem_sigma.mp z.property
    obtain ⟨hb,hbb⟩ := mem_filter.mp (mem_product.mp hf).1
    exact ⟨he,hb,(mem_filter.mp (hR he)).2,(mem_filter.mp (hB hb)).2,hbb⟩
  let qf (z : ↥D) : Quad n := by
    obtain ⟨_,_,ha,hb,h₀,h₁,h₂,h₃⟩ := spec z
    let a := orient z.val.fst z.val.snd.2.1
    let b := orient z.val.snd.1 z.val.snd.2.2
    refine quadFour a.1 a.2 b.1 b.2 ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      cases ha₀ : z.val.snd.2.1 <;> cases hb₀ : z.val.snd.2.2 <;>
        simp [a,b,orient,ha₀,hb₀,ha.ne,ha.ne',hb.ne,hb.ne',h₀,h₁,h₂,h₃,
          Ne.symm h₀,Ne.symm h₁,Ne.symm h₂,Ne.symm h₃]
  have qr (z : ↥D) : canon (qf z 0) (qf z 1)=z.val.fst := orient_canon _ (spec z).2.2.1 _
  have qb (z : ↥D) : canon (qf z 2) (qf z 3)=z.val.snd.1 := orient_canon _ (spec z).2.2.2.1 _
  let enc : ↥D → ↥(goodQuads R B) := fun z => ⟨qf z,by
    simp only [goodQuads,mem_filter,mem_univ,true_and,good,qr,qb]
    exact ⟨(spec z).1,(spec z).2.1⟩⟩
  have inj : Function.Injective enc := by
    intro x y h
    have he := congrArg Subtype.val h
    change qf x=qf y at he
    have ha : x.val.fst=y.val.fst := (qr x).symm.trans
      ((congrArg (fun q : Quad n => canon (q 0) (q 1)) he).trans (qr y))
    have hb : x.val.snd.1=y.val.snd.1 := (qb x).symm.trans
      ((congrArg (fun q : Quad n => canon (q 2) (q 3)) he).trans (qb y))
    have h₁ := congrArg (fun q : Quad n => q 0) he
    have h₂ := congrArg (fun q : Quad n => q 2) he
    change (orient x.val.fst x.val.snd.2.1).1=(orient y.val.fst y.val.snd.2.1).1 at h₁
    change (orient x.val.snd.1 x.val.snd.2.2).1=(orient y.val.snd.1 y.val.snd.2.2).1 at h₂
    rw [← ha] at h₁
    rw [← hb] at h₂
    have h₁' := orient_inj _ (spec x).2.2.1 h₁
    have h₂' := orient_inj _ (spec x).2.2.2.1 h₂
    apply Subtype.ext
    rcases x with ⟨⟨_,_,_,_⟩,_⟩
    rcases y with ⟨⟨_,_,_,_⟩,_⟩
    simp_all
  have hl := Fintype.card_le_of_injective enc inj
  simp only [Fintype.card_coe] at hl
  exact hD.trans hl

theorem dense_quads {n : ℕ} (hn : 256≤n) (R B : Finset (Pair n))
    (hR : R⊆pairs n) (hB : B⊆pairs n)
    (hred : (pairs n).card≤3*R.card) (hblue : (pairs n).card≤3*B.card)
    (hSum : R.card+B.card=(pairs n).card) :
    Fintype.card (Quad n) ≤ 8*(goodQuads R B).card := by
  classical
  have h := pairs_count n
  have hn' : 92*n≤n*n := Nat.mul_le_mul_right n (by omega)
  have ht : 2*n ≤ B.card := by omega
  have he : B.card-2*n+2*n=B.card := Nat.sub_add_cancel ht
  have jn : (n*n)*(n*n) ≤ 8*(4*R.card*(B.card-2*n)) := by
    by_cases hb : (pairs n).card ≤ 2*R.card
    · have h1 : 2*(n*n) ≤ 9*R.card := by omega
      have h2 : n*n ≤ 7*(B.card-2*n) := by omega
      have hh := Nat.mul_le_mul h1 h2
      have h3 : (2*(n*n))*(n*n)=2*((n*n)*(n*n)) := by ring
      have h4 : (9*R.card)*(7*(B.card-2*n))=63*(R.card*(B.card-2*n)) := by ring
      have h5 : 8*(4*R.card*(B.card-2*n))=32*(R.card*(B.card-2*n)) := by ring
      rw [h3,h4] at hh
      rw [h5]
      omega
    · have h1 : 2*(n*n) ≤ 13*R.card := by omega
      have h2 : 2*(n*n) ≤ 9*(B.card-2*n) := by omega
      have hh := Nat.mul_le_mul h1 h2
      have h3 : (2*(n*n))*(2*(n*n))=4*((n*n)*(n*n)) := by ring
      have h4 : (13*R.card)*(9*(B.card-2*n))=117*(R.card*(B.card-2*n)) := by ring
      have h5 : 8*(4*R.card*(B.card-2*n))=32*(R.card*(B.card-2*n)) := by ring
      rw [h3,h4] at hh
      rw [h5]
      omega
  have hu : Fintype.card (Quad n) ≤ n^4 := by
    have hc := Fintype.card_le_of_injective (fun q : Quad n => (q : Fin 4→Fin n))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
    simpa [Fintype.card_fun] using hc
  calc
    _ ≤ n^4 := hu
    _ = (n*n)*(n*n) := by ring
    _ ≤ _ := jn.trans (Nat.mul_le_mul_left _ (card_good R B hR hB))

theorem embeddings_reorder {A V : Type} [Fintype V] (p q : A ↪ V) :
    ∃ σ : Equiv.Perm V, ∀ a, σ (p a)=q a := by
  classical
  let L := Set.range p
  let R := Set.range q
  let eL : A ≃ L := Equiv.ofInjective p p.injective
  let eR : A ≃ R := Equiv.ofInjective q q.injective
  let b := eL.symm.trans eR
  have hc : Fintype.card (Lᶜ : Set V) = Fintype.card (Rᶜ : Set V) := by
    change Fintype.card {v // ¬ v∈L} = Fintype.card {v // ¬ v∈R}
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,Fintype.card_congr b]
  let c := Fintype.equivOfCardEq hc
  let f : Equiv.Perm V := (Equiv.Set.sumCompl L).symm.trans
    ((Equiv.sumCongr b c).trans (Equiv.Set.sumCompl R))
  refine ⟨f,fun a => ?_⟩
  change f (eL a).val = (eR a).val
  simp [f,b,Equiv.Set.sumCompl_symm_apply]

def act {n : ℕ} (p : Perm n) (q : Quad n) : Quad n := q.trans p.toEmbedding

noncomputable def fibre {n : ℕ} (a b : Quad n) : Finset (Perm n) := by
  classical exact univ.filter (fun p => act p a=b)

theorem fibre_mem {n : ℕ} {a b : Quad n} {p : Perm n} :
    p∈fibre a b ↔ act p a=b := by
  classical simp [fibre]

theorem all_fibres {n : ℕ} (a b c : Quad n) : (fibre a b).card=(fibre a c).card := by
  classical
  obtain ⟨σ,hσ⟩ := embeddings_reorder b c
  let f (p : Perm n) := p.trans σ
  have he : ∀ (p : Perm n), act p a=b → act (f p) a=c := by
    intro p hp
    apply Function.Embedding.ext
    intro i
    change σ (p (a i))=c i
    rw [show p (a i)=b i from congrArg (fun q : Quad n => q i) hp,hσ]
  have hin : Function.Injective f := by
    intro p q h
    apply Equiv.ext
    intro i
    apply σ.injective
    exact congrArg (fun z : Perm n => z i) h
  have hs : Set.SurjOn f (↑(fibre a b)) ↑(fibre a c) := by
    intro p hp
    let q := p.trans σ.symm
    have ha := fibre_mem.mp hp
    refine ⟨q,fibre_mem.mpr ?_,?_⟩
    · apply Function.Embedding.ext
      intro i
      change σ.symm (p (a i))=b i
      exact σ.symm_apply_eq.mpr ((congrArg (fun q : Quad n => q i) ha).trans (hσ i).symm)
    · apply Equiv.ext
      intro i
      change σ (σ.symm (p i))=p i
      exact σ.apply_symm_apply _
  exact le_antisymm (card_le_card_of_injOn f
    (fun p hp => fibre_mem.mpr (he p (fibre_mem.mp hp))) hin.injOn) (card_le_card_of_surjOn f hs)

noncomputable def pullGood {n : ℕ} (A : Finset (Quad n)) (q : Quad n) : Finset (Perm n) := by
  classical exact univ.filter (fun p => act p q ∈ A)

theorem each_trial {n : ℕ} (A : Finset (Quad n)) (hA : Fintype.card (Quad n)≤8*A.card) (q : Quad n) :
    Fintype.card (Perm n) ≤ 8*(pullGood A q).card := by
  classical
  let c := (fibre q q).card
  have h1 : Fintype.card (Perm n)=Fintype.card (Quad n)*c := by
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Perm n)))
      (t := (univ : Finset (Quad n))) (f := fun p => act p q) (fun _ _ => mem_univ _)
    have hh (p : Quad n) (_ : p ∈ (univ : Finset (Quad n))) :
        ((univ : Finset (Perm n)).filter (fun u => act u q=p)).card = c :=
      all_fibres q p q
    rw [sum_const_nat hh,card_univ,card_univ] at h
    exact h
  have h2 : (pullGood A q).card = A.card*c := by
    have h := card_eq_sum_card_fiberwise (s := pullGood A q) (t := A)
      (f := fun p => act p q) (fun p hp => (mem_filter.mp hp).2)
    have hF (p : Quad n) (hp : p∈A) :
        ((pullGood A q).filter (fun u => act u q=p)).card = c := by
      have hh : (pullGood A q).filter (fun u => act u q=p) = fibre q p := by
        ext u
        simp only [mem_filter,fibre_mem]
        exact ⟨And.right,fun hu => ⟨mem_filter.mpr ⟨mem_univ _,hu.symm ▸ hp⟩,hu⟩⟩
      rw [hh]
      exact all_fibres q p q
    rwa [sum_const_nat hF] at h
  rw [h1,h2]
  exact (Nat.mul_le_mul_right c hA).trans_eq (Nat.mul_assoc _ _ _)

noncomputable def overlap {n t : ℕ} (A : Finset (Quad n)) (q : Fin t × Fin t → Quad n) (p : Perm n) :
    Finset (Fin t × Fin t) := by
  classical exact univ.filter (fun i => act p (q i) ∈ A)

theorem find_layout {n t : ℕ} (A : Finset (Quad n)) (hA : Fintype.card (Quad n)≤8*A.card)
    (q : Fin t × Fin t → Quad n) : ∃ p, t*t ≤ 8*(overlap A q p).card := by
  classical
  have hs : (∑ p, (overlap A q p).card) = ∑ i, (pullGood A (q i)).card := by
    simp only [overlap,pullGood,card_filter]
    rw [sum_comm]
  have hg : (Fintype.card (Perm n))*(t*t) ≤ 8*(∑ p, (overlap A q p).card) := by
    rw [hs,Finset.mul_sum]
    calc
      _ = ∑ _ : Fin t × Fin t, Fintype.card (Perm n) := by simp [Fintype.card_prod,Nat.mul_comm]
      _ ≤ _ := sum_le_sum (fun i _ => each_trial A hA (q i))
  by_contra! hn
  have hh := sum_lt_sum (s := (univ : Finset (Perm n))) (fun p _ => (hn p).le)
    ⟨Equiv.refl _,mem_univ _,hn (Equiv.refl _)⟩
  have hp : (∑ p : Perm n, 8*(overlap A q p).card) < ∑ _p : Perm n, t*t := hh
  rw [← Finset.mul_sum] at hp
  have hr : (∑ _p : Perm n, t*t) = Fintype.card (Perm n)*(t*t) := by simp
  rw [hr] at hp
  exact (not_lt_of_ge hg) hp

abbrev C := Fin 3
abbrev V3 (v : ℕ) := Fin v ⊕ C
abbrev Slot := (C × Fin 4) ⊕ (Bool ⊕ (Bool × C))
abbrev Term (v : ℕ) := V3 v ⊕ Slot
abbrev Arcs (v : ℕ) := List (V3 v × V3 v)

def cond (a : C) {α : Type} (u v w : α) := if a=0 then u else if a=1 then v else w

theorem cond_map {α β : Type} (f : α→β) (a : C) (u v w : α) :
    f (cond a u v w)=cond a (f u) (f v) (f w) := by
  by_cases h0 : a=0 <;> by_cases h1 : a=1 <;> simp [cond,h0,h1]

def a0 {v : ℕ} (i : C) : Term v := .inl (.inr i)
def a1 {v : ℕ} (i : C) (j : Fin 4) : Term v := .inr (.inl (i,j))
def a2 {v : ℕ} (b : Bool) : Term v := .inr (.inr (.inl b))
def a3 {v : ℕ} (b : Bool) (i : C) : Term v := .inr (.inr (.inr (b,i)))

def conEdges {v : ℕ} (i t : C) (z : V3 v) : List (Term v × Term v) :=
  [(a1 i 0,a0 2),(a1 i 1,a0 0),(a1 i 2,a0 1),
   (a1 i 0,a1 i 1),(a1 i 1,a1 i 2),(a1 i 2,a1 i 0),
   (a1 i 3,a0 (cond t 1 2 0)),(a1 i 3,.inl z),(a1 i 3,cond t (a1 i 1) (a1 i 2) (a1 i 0))]

def triEdges {v : ℕ} (b : Bool) (x y z : Term v) : List (Term v × Term v) :=
  [(a3 b 0,a3 b 1),(a3 b 1,a3 b 2),(a3 b 2,a3 b 0),(a3 b 0,x),(a3 b 1,y),(a3 b 2,z)]

def banEdges {v : ℕ} (x : C → V3 v) (f : C → C) : List (Term v × Term v) :=
  (((List.finRange 3).flatMap (fun i => conEdges i (f i) (x i)) ++
    [(a2 false,a0 2),(a2 true,a0 2),(a2 false,a2 true)]) ++
    triEdges false (a1 0 0) (a1 1 0) (a2 false)) ++
    triEdges true (a2 true) (a1 2 0) (a0 0)

def NAE (a b c : C) := ¬(a=b ∧ b=c)

def Con (c x b y z t : C) : Prop :=
  y ≠ 0 ∧ z ≠ 1 ∧ b ≠ y ∧ y ≠ z ∧ z ≠ b ∧
    t ≠ cond c 1 2 0 ∧ t ≠ x ∧ t ≠ cond c y z b

def Tri (a b c x y z : C) : Prop :=
  x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ x ≠ a ∧ y ≠ b ∧ z ≠ c

theorem con_exists : ∀ c x b : C, b ≠ 2 →
    ((∃ y z t, Con c x b y z t) ↔ (b=1 → x ≠ c)) := by
  unfold Con cond
  decide +kernel

theorem tri_exists : ∀ a b c : C, (∃ x y z, Tri a b c x y z) ↔ NAE a b c := by
  unfold Tri NAE
  decide +kernel

theorem bridge_exists : ∀ a b c : C, a≠2 → b≠2 → c≠2 →
    ((∃ m n : C, m≠2 ∧ n≠2 ∧ m≠n ∧ NAE a b m ∧ NAE n c 0) ↔
      (a=1 ∨ b=1 ∨ c=1)) := by
  unfold NAE
  decide +kernel

def RelList {V : Type} (col : V→C) (L : List (V×V)) : Prop :=
  ∀ e∈L, col e.1≠col e.2

theorem rr_nil {V : Type} (c : V→C) : RelList c [] := by simp [RelList]

theorem rr_cons {V : Type} (c : V→C) (e : V×V) (l : List (V×V)) :
    RelList c (e::l) ↔ c e.1≠c e.2 ∧ RelList c l := by
  constructor
  · intro h
    exact ⟨h e (by simp),fun q hq => h q (List.mem_cons_of_mem _ hq)⟩
  · rintro ⟨h,hp⟩ q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact h
    · exact hp q hq

theorem rr_append {V : Type} (c : V→C) (l r : List (V×V)) :
    RelList c (l++r) ↔ RelList c l ∧ RelList c r := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append.mpr (Or.inl he)),
      fun e he => h e (List.mem_append.mpr (Or.inr he))⟩
  · rintro ⟨h,hp⟩ e he
    exact (List.mem_append.mp he).elim (h e) (hp e)

theorem rr_map {U V : Type} (f : U→V) (c : V→C) (l : List (U×U)) :
    RelList c (l.map (fun e => (f e.1,f e.2))) ↔ RelList (c ∘ f) l := by
  constructor
  · intro h e he
    exact h _ (List.mem_map.mpr ⟨e,he,rfl⟩)
  · intro h e he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    exact h q hq

theorem rr_flat {I V : Type} (c : V→C) (l : List I) (f : I→List (V×V)) :
    RelList c (l.flatMap f) ↔ ∀ i∈l, RelList c (f i) := by
  constructor
  · intro h i hi e he
    exact h e (List.mem_flatMap.mpr ⟨i,hi,he⟩)
  · intro h e he
    obtain ⟨i,hi,hp⟩ := List.mem_flatMap.mp he
    exact h i hi e hp

/-
theorem con_read {v : ℕ} (b : V3 v→C) (hb : ∀ a, b (.inr a)=a)
    (y : Slot→C) (i t : C) (x : V3 v) :
    RelList (Sum.elim b y) (conEdges i t x) ↔ y (.inl (i,0))≠2 ∧
      Con t (b x) (y (.inl (i,0))) (y (.inl (i,1))) (y (.inl (i,2))) (y (.inl (i,3))) := by
  simp only [conEdges,rr_cons,rr_nil,and_true,Con,cond_map,a0,a1,Sum.elim_inl,Sum.elim_inr,hb]
  by_cases h0 : t=0 <;> by_cases h1 : t=1 <;> simp [cond,h0,h1,hb]

theorem tri_read {v : ℕ} (b : V3 v→C) (y : Slot→C) (a : Bool) (x₀ x₁ x₂ : Term v) :
    RelList (Sum.elim b y) (triEdges a x₀ x₁ x₂) ↔
      Tri (Sum.elim b y x₀) (Sum.elim b y x₁) (Sum.elim b y x₂)
        (y (.inr (.inr (a,0)))) (y (.inr (.inr (a,1)))) (y (.inr (.inr (a,2)))) := by
  simp only [triEdges,rr_cons,rr_nil,and_true,Tri,a3,Sum.elim_inr]

theorem ban_spec {v : ℕ} (b : V3 v→C) (hb : ∀ a, b (.inr a)=a) (x : C→V3 v) (f : C→C) :
    (∃ y : Slot→C, RelList (Sum.elim b y) (banEdges x f)) ↔ ∃ i, b (x i)≠f i := by
  simp only [banEdges,rr_append,rr_flat,List.mem_finRange,con_read b hb,rr_cons,rr_nil,
    and_true,tri_read,a0,a1,a2,Sum.elim_inl,Sum.elim_inr,hb]
  constructor
  · rintro ⟨y,⟨⟨hY,hm,hn,hmn⟩,h0⟩,h1⟩
    let a (i : C) := y (.inl (i,0))
    let m := y (.inr (.inl false))
    let n := y (.inr (.inl true))
    have t0 : NAE (a 0) (a 1) m := (tri_exists _ _ _).1 ⟨_,_,_,h0⟩
    have t1 : NAE n (a 2) 0 := (tri_exists _ _ _).1 ⟨_,_,_,h1⟩
    have hchoice := (bridge_exists (a 0) (a 1) (a 2)
      (hY 0 trivial).1 (hY 1 trivial).1 (hY 2 trivial).1).1 ⟨m,n,hm,hn,hmn,t0,t1⟩
    have cert (i : C) (hi : a i=1) : b (x i)≠f i :=
      (con_exists (f i) (b (x i)) (a i) (hY i trivial).1).1 ⟨_,_,_,(hY i trivial).2⟩ hi
    rcases hchoice with h|h|h
    · exact ⟨0,cert 0 h⟩
    · exact ⟨1,cert 1 h⟩
    · exact ⟨2,cert 2 h⟩
  · rintro ⟨i,hi⟩
    let a (j : C) : C := if b (x j)=f j then 0 else 1
    have ha (j : C) : a j≠2 := by unfold a; split <;> decide
    have hcert (j : C) : a j=1 → b (x j)≠f j := by by_cases h : b (x j)=f j <;> simp [a,h]
    have h1 : a i=1 := by simp [a,hi]
    have choice' : a 0=1 ∨ a 1=1 ∨ a 2=1 := by
      fin_cases i
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    choose y z t hy using fun j => (con_exists (f j) (b (x j)) (a j) (ha j)).2 (hcert j)
    obtain ⟨m,n,hm,hn,hmn,h0,h2⟩ :=
      (bridge_exists (a 0) (a 1) (a 2) (ha 0) (ha 1) (ha 2)).2 choice'
    obtain ⟨x0,x1,x2,hx⟩ := (tri_exists (a 0) (a 1) m).2 h0
    obtain ⟨z0,z1,z2,hz⟩ := (tri_exists n (a 2) 0).2 h2
    let u : Slot→C
      | .inl (i,j) => (![a i,y i,z i,t i] : Fin 4 → C) j
      | .inr (.inl b) => if b then n else m
      | .inr (.inr (b,i)) => if b then (![z0,z1,z2] : C→C) i else (![x0,x1,x2] : C→C) i
    refine ⟨u,⟨⟨?_,?_,?_,?_⟩,?_⟩,?_⟩
    · intro j _
      exact ⟨ha j,hy j⟩
    · exact hm
    · exact hn
    · exact hmn
    · exact hx
    · exact hz

abbrev Clause (v : ℕ) := (C→V3 v) × (C→C)

def noClause {v : ℕ} (b : V3 v→C) (cl : Clause v) :=
  ∃ j, b (cl.1 j)≠cl.2 j

def cl2 {v : ℕ} (a b : V3 v) (x y : C) : Clause v :=
  (![a,b,.inr 0],![x,y,0])

def cl3 {v : ℕ} (a b c : V3 v) (x y z : C) : Clause v :=
  (![a,b,c],![x,y,z])

theorem no_cl2 {v : ℕ} (b : V3 v→C) (hb : ∀ a, b (.inr a)=a)
    (a d : V3 v) (x y : C) :
    noClause b (cl2 a d x y) ↔ b a≠x ∨ b d≠y := by
  constructor
  · rintro ⟨j,hj⟩
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr hj
    · exact False.elim (hj (hb 0))
  · rintro (h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩

theorem no_cl3 {v : ℕ} (b : V3 v→C)
    (a d e : V3 v) (x y z : C) :
    noClause b (cl3 a d e x y z) ↔ b a≠x ∨ b d≠y ∨ b e≠z := by
  constructor
  · rintro ⟨j,hj⟩
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr hj)
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩

def NS (t : ℕ) := 6*t+2

def major {t : ℕ} (a : Fin 4) (i : Fin t) : V3 (NS t) :=
  .inl ⟨a.val*t+i.val,by
    have h := Nat.mul_le_mul_right t (show a.val+1≤4 from a.isLt)
    have hb := i.isLt
    unfold NS
    rw [Nat.add_mul,one_mul] at h
    omega⟩

def state {t : ℕ} (b : Bool) (i : Fin (t+1)) : V3 (NS t) :=
  .inl ⟨4*t+(if b then t+1 else 0)+i.val,by
    have hi := i.isLt
    cases b <;> simp [NS] <;> omega⟩

theorem major_sep {t : ℕ} {a b : Fin 4} {i j : Fin t} (h : major a i=major b j) :
    a=b ∧ i=j := by
  have hA : a.val*t+i.val=b.val*t+j.val := congrArg Fin.val (Sum.inl.inj h)
  have hi := i.isLt
  have hj := j.isLt
  have hah : a.val=b.val := by
    by_contra h
    rcases lt_or_gt_of_ne h with hab|hab
    · have hm := Nat.mul_le_mul_right t (Nat.succ_le_of_lt hab)
      rw [Nat.succ_mul] at hm
      omega
    · have hm := Nat.mul_le_mul_right t (Nat.succ_le_of_lt hab)
      rw [Nat.succ_mul] at hm
      omega
  rw [hah] at hA
  exact ⟨Fin.ext hah,Fin.ext (by omega)⟩

theorem state_sep {t : ℕ} {b b' : Bool} {i j : Fin (t+1)} (h : state b i=state b' j) :
    b=b' ∧ i=j := by
  have he : 4*t+(if b then t+1 else 0)+i.val=4*t+(if b' then t+1 else 0)+j.val :=
    congrArg Fin.val (Sum.inl.inj h)
  have hi := i.isLt
  have hj := j.isLt
  cases b <;> cases b' <;> simp at he ⊢ <;> first | omega | apply Fin.ext; omega

theorem major_ne_state {t : ℕ} (a : Fin 4) (i : Fin t) (b : Bool) (j : Fin (t+1)) :
    major a i≠state b j := by
  intro h
  have he : a.val*t+i.val=4*t+(if b then t+1 else 0)+j.val := congrArg Fin.val (Sum.inl.inj h)
  have hupper := Nat.mul_le_mul_right t (show a.val+1≤4 from a.isLt)
  have hi := i.isLt
  rw [Nat.add_mul,one_mul] at hupper
  cases b <;> simp at he <;> omega

theorem major_ne_pal {t : ℕ} (a : Fin 4) (i : Fin t) (c : C) : major a i≠Sum.inr c := by
  simp [major]

theorem state_ne_pal {t : ℕ} (a : Bool) (i : Fin (t+1)) (c : C) : state a i≠Sum.inr c := by
  simp [state]

def natState {t : ℕ} (c : V3 (NS t)→C) (b : Bool) (j : ℕ) := c (state b ⟨min t j,by omega⟩)

theorem state_nat {t : ℕ} (c : V3 (NS t)→C) (b : Bool) (i : Fin (t+1)) :
    natState c b i.val = c (state b i) := by
  have hi : i.val≤t := by have := i.isLt; omega
  have he : (⟨min t i.val,by omega⟩ : Fin (t+1))=i := Fin.ext (min_eq_right hi)
  exact congrArg (c ∘ state b) he

def selectClauses (t : ℕ) (side : Bool) : List (Clause (NS t)) :=
  (List.finRange t).flatMap (fun i => [
    cl2 (state side i.castSucc) (state side i.succ) 1 0,
    cl2 (state side i.castSucc) (major (if side then 2 else 0) i) 0 2,
    cl2 (state side i.succ) (major (if side then 2 else 0) i) 1 2,
    cl3 (state side i.castSucc) (state side i.succ) (major (if side then 2 else 0) i) 0 1 1,
    cl2 (state side i.castSucc) (major (if side then 3 else 1) i) 0 2,
    cl2 (state side i.succ) (major (if side then 3 else 1) i) 1 2,
    cl3 (state side i.castSucc) (state side i.succ) (major (if side then 3 else 1) i) 0 1 0])

def boundary (t : ℕ) (side : Bool) : Arcs (NS t) :=
  [(state side 0,.inr 1),(state side (Fin.last t),.inr 0)] ++
   (List.finRange (t+1)).map (fun i => (state side i,.inr 2))

def palettePairs (v : ℕ) : Arcs v :=
  [(.inr 0,.inr 1),(.inr 1,.inr 2),(.inr 2,.inr 0)]

def rPattern {t : ℕ} (i : Fin t) (j : Fin t) : C := if i.val=j.val then 2 else if i.val<j.val then 0 else 1
def bPattern {t : ℕ} (i : Fin t) (j : Fin t) : C := if i.val=j.val then 2 else if i.val<j.val then 1 else 0

theorem is01 : ∀ a : C, a≠2 → a=0 ∨ a=1 := by decide +kernel

-- The two zero tests in each ternary transition together mean “not both”.
def gateClauses (t : ℕ) (side : Bool) : List (Clause (NS t)) :=
  (List.finRange t).flatMap (fun i => [
    cl2 (state side i.castSucc) (state side i.succ) 1 0,
    cl3 (state side i.castSucc) (state side i.succ) (major (if side then 2 else 0) i) 0 0 2,
    cl3 (state side i.castSucc) (state side i.succ) (major (if side then 2 else 0) i) 1 1 2,
    cl3 (state side i.castSucc) (state side i.succ) (major (if side then 2 else 0) i) 0 1 0,
    cl3 (state side i.castSucc) (state side i.succ) (major (if side then 2 else 0) i) 0 1 1,
    cl3 (state side i.castSucc) (state side i.succ) (major (if side then 3 else 1) i) 0 0 2,
    cl3 (state side i.castSucc) (state side i.succ) (major (if side then 3 else 1) i) 1 1 2,
    cl3 (state side i.castSucc) (state side i.succ) (major (if side then 3 else 1) i) 0 1 0,
    cl3 (state side i.castSucc) (state side i.succ) (major (if side then 3 else 1) i) 0 1 1,
    cl3 (state side i.castSucc) (state side i.succ) (major (if side then 2 else 0) i)
      0 0 (if side then 1 else 0),
    cl3 (state side i.castSucc) (state side i.succ) (major (if side then 2 else 0) i)
      1 1 (if side then 0 else 1),
    cl3 (state side i.castSucc) (state side i.succ) (major (if side then 3 else 1) i)
      0 0 (if side then 0 else 1),
    cl3 (state side i.castSucc) (state side i.succ) (major (if side then 3 else 1) i)
      1 1 (if side then 1 else 0)])

def stage (a b c d : C) (side : Bool) : Prop :=
  (a≠1 ∨ b≠0) ∧
  (a≠0 ∨ b≠0 ∨ c≠2) ∧ (a≠1 ∨ b≠1 ∨ c≠2) ∧
  (a≠0 ∨ b≠1 ∨ c≠0) ∧ (a≠0 ∨ b≠1 ∨ c≠1) ∧
  (a≠0 ∨ b≠0 ∨ d≠2) ∧ (a≠1 ∨ b≠1 ∨ d≠2) ∧
  (a≠0 ∨ b≠1 ∨ d≠0) ∧ (a≠0 ∨ b≠1 ∨ d≠1) ∧
  (a≠0 ∨ b≠0 ∨ c≠(if side then 1 else 0)) ∧
  (a≠1 ∨ b≠1 ∨ c≠(if side then 0 else 1)) ∧
  (a≠0 ∨ b≠0 ∨ d≠(if side then 0 else 1)) ∧
  (a≠1 ∨ b≠1 ∨ d≠(if side then 1 else 0))

def codeR (s : Bool) (a b : C) : C := if a≠b then 2 else if a=0 then (if s then 0 else 1) else (if s then 1 else 0)
def codeB (s : Bool) (a b : C) : C := if a≠b then 2 else if a=0 then (if s then 1 else 0) else (if s then 0 else 1)

abbrev Small := Fin 10 ⊕ (Fin 4 ⊕ Bool)

def smallEdges : List (Small×Small) :=
  [(Sum.inl 0,Sum.inr (.inl 0)),(Sum.inl 0,Sum.inr (.inr true)),
   (Sum.inl 1,Sum.inr (.inl 1)),(Sum.inl 1,Sum.inr (.inr true)),
   (Sum.inl 2,Sum.inr (.inl 2)),(Sum.inl 2,Sum.inr (.inr false)),
   (Sum.inl 3,Sum.inr (.inl 2)),(Sum.inl 3,Sum.inr (.inr false)),
   (Sum.inl 3,Sum.inl 2),(Sum.inl 3,Sum.inr (.inl 0)),
   (Sum.inl 4,Sum.inr (.inl 2)),(Sum.inl 4,Sum.inr (.inr true)),
   (Sum.inl 5,Sum.inr (.inl 2)),(Sum.inl 5,Sum.inr (.inr true)),
   (Sum.inl 5,Sum.inl 4),(Sum.inl 5,Sum.inr (.inl 1)),
   (Sum.inl 6,Sum.inr (.inl 3)),(Sum.inl 6,Sum.inr (.inr true)),
   (Sum.inl 7,Sum.inr (.inl 3)),(Sum.inl 7,Sum.inr (.inr true)),
   (Sum.inl 7,Sum.inl 6),(Sum.inl 7,Sum.inl 0),
   (Sum.inl 8,Sum.inr (.inl 3)),(Sum.inl 8,Sum.inr (.inr false)),
   (Sum.inl 9,Sum.inr (.inl 3)),(Sum.inl 9,Sum.inr (.inr false)),
   (Sum.inl 9,Sum.inl 8),(Sum.inl 9,Sum.inl 1)]

def termBound (a b c d : C) : Fin 4 ⊕ Bool → C :=
  Sum.elim (![a,b,c,d] : Fin 4→C) (fun j => if j then 1 else 0)

theorem decoder (a b c d : C) (ha : a≠2) (hb : b≠2) :
    (∃ x : Fin 10→C, RelList (Sum.elim x (termBound a b c d)) smallEdges) ↔
      c=codeR false a b ∧ d=codeB false a b := by
  simp only [smallEdges,rr_cons,rr_nil,and_true,Sum.elim_inl,Sum.elim_inr,termBound]
  change (∃ x : Fin 10→C,
    x 0 ≠ a ∧ x 0 ≠ 1 ∧ x 1 ≠ b ∧ x 1 ≠ 1 ∧
    x 2 ≠ c ∧ x 2 ≠ 0 ∧ x 3 ≠ c ∧ x 3 ≠ 0 ∧ x 3 ≠ x 2 ∧ x 3 ≠ a ∧
    x 4 ≠ c ∧ x 4 ≠ 1 ∧ x 5 ≠ c ∧ x 5 ≠ 1 ∧ x 5 ≠ x 4 ∧ x 5 ≠ b ∧
    x 6 ≠ d ∧ x 6 ≠ 1 ∧ x 7 ≠ d ∧ x 7 ≠ 1 ∧ x 7 ≠ x 6 ∧ x 7 ≠ x 0 ∧
    x 8 ≠ d ∧ x 8 ≠ 0 ∧ x 9 ≠ d ∧ x 9 ≠ 0 ∧ x 9 ≠ x 8 ∧ x 9 ≠ x 1) ↔ _
  have main : ∀ a b c d : C, a≠2 → b≠2 →
      ((∃ u v : C, u≠a ∧ u≠1 ∧ v≠b ∧ v≠1 ∧
        (∃ r, r≠c ∧ r≠0 ∧ ∃ s, s≠c ∧ s≠0 ∧ s≠r ∧ s≠a) ∧
        (∃ r, r≠c ∧ r≠1 ∧ ∃ s, s≠c ∧ s≠1 ∧ s≠r ∧ s≠b) ∧
        (∃ r, r≠d ∧ r≠1 ∧ ∃ s, s≠d ∧ s≠1 ∧ s≠r ∧ s≠u) ∧
        (∃ r, r≠d ∧ r≠0 ∧ ∃ s, s≠d ∧ s≠0 ∧ s≠r ∧ s≠v)) ↔
        c=codeR false a b ∧ d=codeB false a b) := by
    unfold codeR codeB
    decide +kernel
  rw [← main a b c d ha hb]
  constructor
  · rintro ⟨x,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,
      h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27⟩
    exact ⟨x 0,x 1,h0,h1,h2,h3,⟨x 2,h4,h5,x 3,h6,h7,h8,h9⟩,
      ⟨x 4,h10,h11,x 5,h12,h13,h14,h15⟩,
      ⟨x 6,h16,h17,x 7,h18,h19,h20,h21⟩,⟨x 8,h22,h23,x 9,h24,h25,h26,h27⟩⟩
  · rintro ⟨u,v,hu,h0,hv,h1,⟨x,hx,h2,y,hy,h3,h4,h5⟩,
      ⟨z,hz,h6,w,hw,h7,h8,h9⟩,⟨e,he,h10,f,hf,h11,h12,h13⟩,
      ⟨g,hg,h14,j,hj,h15,h16,h17⟩⟩
    exact ⟨![u,v,x,y,z,w,e,f,g,j],hu,h0,hv,h1,hx,h2,hy,h3,h4,h5,
      hz,h6,hw,h7,h8,h9,he,h10,hf,h11,h12,h13,hg,h14,hj,h15,h16,h17⟩

theorem decoder_side (s : Bool) (a b c d : C) (ha : a≠2) (hb : b≠2) :
    (∃ x : Fin 10→C, RelList (Sum.elim x (termBound a b (if s then d else c) (if s then c else d)))
      smallEdges) ↔ c=codeR s a b ∧ d=codeB s a b := by
  cases s
  · exact decoder a b c d ha hb
  · change (∃ x : Fin 10→C, RelList (Sum.elim x (termBound a b d c)) smallEdges) ↔ _
    rw [decoder a b d c ha hb]
    have h : ∀ a b : C, codeR false a b=codeB true a b ∧ codeB false a b=codeR true a b := by
      unfold codeR codeB
      decide +kernel
    rw [(h a b).1,(h a b).2]
    tauto

def SelectorV (t : ℕ) := 30*t+5
abbrev Aux (t : ℕ) := (Bool × Fin t) × Fin 10
abbrev SV (t : ℕ) := V3 (NS t) ⊕ (Aux t ⊕ (Fin 4 × Fin t))

def control {t : ℕ} (s : Bool) (i : Fin t) (j : Fin 10) : SV t := .inr (.inl ((s,i),j))
def endpoint {t : ℕ} (a : Fin 4) (i : Fin t) : SV t := .inr (.inr (a,i))

def plant {t : ℕ} (s : Bool) (i : Fin t) : Small→SV t :=
  Sum.elim (control s i) (Sum.elim (fun j =>
    Sum.inl ((![state s i.castSucc,state s i.succ,
      major (if s then 3 else 0) i,major (if s then 2 else 1) i] : Fin 4→V3 (NS t)) j))
    (fun b => Sum.inl (.inr (if b then 1 else 0))))

def known (t : ℕ) : Arcs (NS t) := (palettePairs (NS t) ++ boundary t false) ++ boundary t true

def coreEdges (t : ℕ) : List (SV t × SV t) :=
  ((known t).map (fun e => (Sum.inl e.1,Sum.inl e.2))) ++
  ((Finset.univ : Finset (Bool×Fin t)).toList).flatMap (fun p =>
    (smallEdges.map (fun e => (plant p.1 p.2 e.1,plant p.1 p.2 e.2))) ++
      [(.inl (state p.1 p.2.castSucc),control p.1 p.2 1)])

def finalColor {t : ℕ} (a : Fin 4) (i j : Fin t) : C :=
  if i=j then (if a=0 ∨ a=2 then 0 else 1) else (if a=0 ∨ a=2 then 1 else 2)

theorem sv_card (t : ℕ) : Fintype.card (SV t) = SelectorV t := by
  simp [SV,V3,Aux,NS,SelectorV,Fintype.card_sum,Fintype.card_prod]
  ring

theorem rk0 {t : ℕ} (i : Fin t) (j : Fin t) :
    codeR false (if j.val<i.val then 1 else 0) (if j.val<i.val+1 then 1 else 0) = rPattern i j := by
  by_cases h : i.val=j.val <;> by_cases hh : i.val<j.val
  all_goals
    by_cases hf : j.val<i.val <;> by_cases hg : j.val<i.val+1 <;>
      simp [codeR,rPattern,h,hh,hf,hg] at * <;> omega

theorem rk1 {t : ℕ} (i : Fin t) (j : Fin t) :
    codeR true (if j.val<i.val then 1 else 0) (if j.val<i.val+1 then 1 else 0) = bPattern i j := by
  by_cases h : i.val=j.val <;> by_cases hh : i.val<j.val
  all_goals
    by_cases hf : j.val<i.val <;> by_cases hg : j.val<i.val+1 <;>
      simp [codeR,bPattern,h,hh,hf,hg] at * <;> omega

theorem bk0 {t : ℕ} (i : Fin t) (j : Fin t) :
    codeB false (if j.val<i.val then 1 else 0) (if j.val<i.val+1 then 1 else 0) = bPattern i j := by
  have h : ∀ a b : C, codeB false a b = codeR true a b := by unfold codeR codeB; decide +kernel
  rw [h,rk1]

theorem bk1 {t : ℕ} (i : Fin t) (j : Fin t) :
    codeB true (if j.val<i.val then 1 else 0) (if j.val<i.val+1 then 1 else 0) = rPattern i j := by
  have h : ∀ a b : C, codeB true a b = codeR false a b := by unfold codeR codeB; decide +kernel
  rw [h,rk0]

def mainVal {t : ℕ} (b : V3 (NS t)→C) (a : Fin 4) (i : Fin t) := b (major a i)

def colorShape {t : ℕ} (c : SV t→C) (i j : Fin t) : Prop :=
  (∀ a, c (endpoint 0 a) = finalColor 0 a i) ∧
  (∀ a, c (endpoint 1 a) = finalColor 1 a i) ∧
  (∀ a, c (endpoint 2 a) = finalColor 2 a j) ∧
  (∀ a, c (endpoint 3 a) = finalColor 3 a j)

theorem read_boundary {t : ℕ} (c : V3 (NS t)→C) (hpal : ∀ a, c (.inr a)=a) (s : Bool) :
    RelList c (boundary t s) ↔
      c (state s 0)=0 ∧ c (state s (Fin.last t))=1 ∧ ∀ j, c (state s j)≠2 := by
  unfold boundary
  rw [rr_append]
  constructor
  · rintro ⟨h₀,h₁⟩
    have hB (i : Fin (t+1)) : c (state s i)≠2 := by
      have h := h₁ _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
      rwa [show c (Sum.inr 2)=2 from hpal _] at h
    have hR (z : C) : z≠1 → z≠2 → z=0 := by fin_cases z <;> decide
    have hS (z : C) : z≠0 → z≠2 → z=1 := by fin_cases z <;> decide
    refine ⟨hR _ ?_ (hB 0),hS _ ?_ (hB (Fin.last t)),hB⟩
    · have h := h₀ (state s 0,.inr 1) (by simp)
      rwa [show c (Sum.inr 1)=1 from hpal _] at h
    · have h := h₀ (state s (Fin.last t),.inr 0) (by simp)
      rwa [show c (Sum.inr 0)=0 from hpal _] at h
  · rintro ⟨h₀,h₁,h₂⟩
    refine ⟨?_,?_⟩
    · simp only [rr_cons,rr_nil,and_true,hpal,h₀,h₁]
      decide
    · intro z hz
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
      simpa only [hpal] using h₂ i

theorem monotone_pick {t : ℕ} (f : Fin (t+1)→C)
    (h0 : f 0=0) (ht : f (Fin.last t)=1) (hb : ∀ i, f i≠2)
    (hm : ∀ i : Fin t, f i.castSucc=1 → f i.succ=1) :
    ∃ j : Fin t, ∀ i : Fin (t+1), f i = if j.val<i.val then 1 else 0 := by
  classical
  have ex : ∃ k, ∃ i : Fin (t+1), i.val=k ∧ f i=1 := ⟨t,Fin.last t,rfl,ht⟩
  obtain ⟨i,hi,hI⟩ := Nat.find_spec ex
  have hpos : 0<i.val := by
    by_contra! htt
    have he : i = 0 := Fin.ext (by simpa using htt)
    rw [he,h0] at hI
    exact (by decide : (0:C)≠1) hI
  let j : Fin t := ⟨i.val-1,by have := i.isLt; omega⟩
  have mono (a : Fin (t+1)) (hle : i.val≤a.val) : f a=1 := by
    have aux (d : ℕ) : ∀ a : Fin (t+1), a.val=i.val+d → f a=1 := by
      induction d with
      | zero =>
        intro a he
        have h : a=i := Fin.ext (by simpa using he)
        simpa only [h] using hI
      | succ d ih =>
        intro a ha
        let b : Fin t := ⟨a.val-1,by have := a.isLt; omega⟩
        have h₂ : b.succ=a := Fin.ext (by change a.val-1+1=a.val; omega)
        have h₁ : b.castSucc.val=i.val+d := by change a.val-1=i.val+d; omega
        rw [← h₂]
        exact hm b (ih b.castSucc h₁)
    exact aux (a.val-i.val) a (by omega)
  refine ⟨j,?_⟩
  intro a
  by_cases h : j.val<a.val
  · have he : i.val≤a.val := by change i.val-1<a.val at h; omega
    simp only [ite_eq_left h]
    exact mono a he
  · rw [ite_eq_right h]
    rcases is01 _ (hb a) with h'|h'
    · exact h'
    · have hl := Nat.find_min' ex ⟨a,rfl,h'⟩
      change i.val-1<a.val → False at h
      omega

theorem pick_code {t : ℕ} (f : Fin (t+1)→C) (j : Fin t)
    (h : ∀ a, f a = if j.val<a.val then 1 else 0) (i : Fin t) :
    codeR false (f i.castSucc) (f i.succ)=rPattern i j ∧
    codeB false (f i.castSucc) (f i.succ)=bPattern i j ∧
    codeR true (f i.castSucc) (f i.succ)=bPattern i j ∧
    codeB true (f i.castSucc) (f i.succ)=rPattern i j := by
  rw [h i.castSucc,h i.succ]
  exact ⟨rk0 i j,bk0 i j,rk1 i j,bk1 i j⟩

theorem plant_col {t : ℕ} (c : SV t→C) (s : Bool) (i : Fin t)
    (hpal : ∀ a, c (.inl (.inr a))=a) :
    c ∘ plant s i = Sum.elim (fun j => c (control s i j))
      (termBound (c (.inl (state s i.castSucc))) (c (.inl (state s i.succ)))
        (c (.inl (major (if s then 3 else 0) i))) (c (.inl (major (if s then 2 else 1) i)))) := by
  funext a
  rcases a with a|(a|a)
  · rfl
  · fin_cases a <;> rfl
  · cases a
    · exact hpal 0
    · exact hpal 1

theorem monotone_bit : ∀ a b x : C, a≠2 → b≠2 → x≠b → x≠1 → a≠x →
    (a=1 → b=1) := by
  decide +kernel

def coreShape {t : ℕ} (c : SV t→C) (i j : Fin t) : Prop :=
  (∀ a, c (.inl (major 0 a)) = rPattern a i) ∧
  (∀ a, c (.inl (major 1 a)) = bPattern a i) ∧
  (∀ a, c (.inl (major 2 a)) = bPattern a j) ∧
  (∀ a, c (.inl (major 3 a)) = rPattern a j)

theorem coloring_read_core {t : ℕ} (c : SV t→C) (hpal : ∀ a, c (.inl (.inr a))=a)
    (hc : RelList c (coreEdges t)) : ∃ i j : Fin t, coreShape c i j := by
  have hmain := (rr_append c _ _).1 hc
  have hknown := (rr_map Sum.inl c (known t)).1 hmain.1
  obtain ⟨⟨_,hf⟩,ht⟩ := (rr_append (c ∘ Sum.inl) _ _).1 hknown
  have each_boundary (s : Bool) : RelList (c ∘ Sum.inl) (boundary t s) := by
    cases s
    · exact hf
    · exact ht
  have FF (s : Bool) := (read_boundary (c ∘ Sum.inl) hpal s).1 (each_boundary s)
  have clause (s : Bool) (i : Fin t) :
      (c (.inl (state s i.castSucc))=1 → c (.inl (state s i.succ))=1) ∧
      c (.inl (major (if s then 2 else 0) i))=
        codeR s (c (.inl (state s i.castSucc))) (c (.inl (state s i.succ))) ∧
      c (.inl (major (if s then 3 else 1) i))=
        codeB s (c (.inl (state s i.castSucc))) (c (.inl (state s i.succ))) := by
    have hE := (rr_flat c _ _).1 hmain.2 (s,i) (by simp)
    obtain ⟨hsmall,hExtra⟩ := (rr_append c _ _).1 hE
    have hP := (rr_map (plant s i) c smallEdges).1 hsmall
    rw [plant_col c s i hpal] at hP
    have hn₁ : c (control s i 1)≠c (.inl (state s i.succ)) := hsmall _
      (List.mem_map.mpr ⟨(.inl 1,.inr (.inl 1)),by simp [smallEdges],rfl⟩)
    have hn₂ : c (control s i 1)≠1 := by
      have H := hsmall _ (List.mem_map.mpr ⟨(.inl 1,.inr (.inr true)),by simp [smallEdges],rfl⟩)
      change c (control s i 1)≠c (.inl (.inr 1)) at H
      rwa [hpal] at H
    have hn₃ : c (.inl (state s i.castSucc))≠c (control s i 1) :=
      hExtra _ (List.mem_singleton_self _)
    refine ⟨monotone_bit _ _ _ ((FF s).2.2 _) ((FF s).2.2 _) hn₁ hn₂ hn₃,?_⟩
    cases s <;>
      apply (decoder_side _ _ _ _ _ ((FF _).2.2 _) ((FF _).2.2 _)).1 <;>
      exact ⟨_,hP⟩
  have pick (s : Bool) : ∃ j : Fin t, ∀ a : Fin (t+1),
      c (.inl (state s a)) = if j.val<a.val then 1 else 0 := by
    obtain ⟨h0,h1,hB⟩ := FF s
    exact monotone_pick (fun a => c (.inl (state s a))) h0 h1 hB (fun i => (clause s i).1)
  obtain ⟨i,hi⟩ := pick false
  obtain ⟨j,hj⟩ := pick true
  refine ⟨i,j,?_ ,?_ ,?_ ,?_⟩
  · intro a
    exact (clause false a).2.1.trans (pick_code _ i hi a).1
  · intro a
    exact (clause false a).2.2.trans (pick_code _ i hi a).2.1
  · intro a
    exact (clause true a).2.1.trans (pick_code _ j hj a).2.2.1
  · intro a
    exact (clause true a).2.2.trans (pick_code _ j hj a).2.2.2

theorem coloring_make_core {t : ℕ} (i j : Fin t) (g : Fin 4 × Fin t → C) :
    ∃ c : SV t→C, RelList c (coreEdges t) ∧ coreShape c i j ∧
      (∀ a, c (.inl (.inr a))=a) ∧ (∀ a k, c (endpoint a k)=g (a,k)) := by
  classical
  let st (s : Bool) (a : Fin (t+1)) : C := if (if s then j else i).val<a.val then 1 else 0
  let main (a : Fin 4) (b : Fin t) : C := (![rPattern b i,bPattern b i,bPattern b j,rPattern b j] : Fin 4→C) a
  let b (z : V3 (NS t)) : C :=
    match z with
    | .inr a => a
    | .inl a =>
      if h : ∃ q : Fin 4 × Fin t, major q.1 q.2 = Sum.inl a then
        main (Classical.choose h).1 (Classical.choose h).2
      else if h : ∃ q : Bool × Fin (t+1), state q.1 q.2 = Sum.inl a then
        st (Classical.choose h).1 (Classical.choose h).2
      else 0
  have hpal (a : C) : b (.inr a)=a := rfl
  have hmain (a : Fin 4) (z : Fin t) : b (major a z)=main a z := by
    cases hu : major a z with
    | inr c => exact False.elim (major_ne_pal a z c hu)
    | inl u =>
      have h : ∃ q : Fin 4×Fin t, major q.1 q.2=Sum.inl u := ⟨(a,z),hu⟩
      have he := major_sep ((Classical.choose_spec h).trans hu.symm)
      simp only [b,dif_pos h,he.1,he.2]
  have hst (s : Bool) (z : Fin (t+1)) : b (state s z)=st s z := by
    cases hZ : state s z with
    | inr a => exact False.elim (state_ne_pal s z a hZ)
    | inl u =>
      have hm : ¬∃ q : Fin 4×Fin t, major q.1 q.2=Sum.inl u := by
        rintro ⟨q,hq⟩
        exact major_ne_state q.1 q.2 s z (hq.trans hZ.symm)
      have h : ∃ q : Bool×Fin (t+1), state q.1 q.2=Sum.inl u := ⟨(s,z),hZ⟩
      have he := state_sep ((Classical.choose_spec h).trans hZ.symm)
      simp only [b,dif_neg hm,dif_pos h,he.1,he.2]
  have each (s : Bool) (a : Fin t) : ∃ y : Fin 10→C,
      RelList (Sum.elim y (termBound (b (state s a.castSucc)) (b (state s a.succ))
        (b (major (if s then 3 else 0) a)) (b (major (if s then 2 else 1) a)))) smallEdges ∧
      b (state s a.castSucc)≠y 1 := by
    have hb (z : Fin (t+1)) : b (state s z)≠2 := by rw [hst]; unfold st; split <;> decide
    have hm (z : Fin t) : b (state s z.castSucc)=1 → b (state s z.succ)=1 := by
      simp only [hst,st,Fin.val_castSucc,Fin.val_succ]
      by_cases h : (if s then j else i).val<z.val
      · have h' : (if s then j else i).val<z.val+1 := by omega
        simp [h,h']
      · simp [h]
    let A := b (state s a.castSucc)
    let B := b (state s a.succ)
    let D := b (major (if s then 3 else 0) a)
    let E := b (major (if s then 2 else 1) a)
    change ∃ y : Fin 10→C, RelList (Sum.elim y (termBound A B D E)) smallEdges ∧ A≠y 1
    have hcode : D=codeR false A B ∧ E=codeB false A B := by
      cases s
      · refine ⟨?_,?_⟩
        · change b (major 0 a)=codeR false (b (state false a.castSucc)) (b (state false a.succ))
          rw [hmain,hst,hst]
          exact (rk0 a i).symm
        · change b (major 1 a)=codeB false (b (state false a.castSucc)) (b (state false a.succ))
          rw [hmain,hst,hst]
          exact (bk0 a i).symm
      · refine ⟨?_,?_⟩
        · change b (major 3 a)=codeR false (b (state true a.castSucc)) (b (state true a.succ))
          rw [hmain,hst,hst]
          exact (rk0 a j).symm
        · change b (major 2 a)=codeB false (b (state true a.castSucc)) (b (state true a.succ))
          rw [hmain,hst,hst]
          exact (bk0 a j).symm
    have hs : ∀ a b : C, a≠2 → b≠2 → (a=1 → b=1) →
        ∃ y : Fin 10→C, RelList (Sum.elim y (termBound a b (codeR false a b) (codeB false a b))) smallEdges ∧
          a≠y 1 := by
      intro a b ha hb hab
      fin_cases a <;> fin_cases b
      all_goals first
        | exact False.elim (ha rfl)
        | exact False.elim (hb rfl)
        | exact False.elim ((by decide : (0:C)≠1) (hab rfl))
        | revert ha hb hab; unfold RelList smallEdges codeR codeB termBound; decide +kernel
    rw [hcode.1,hcode.2]
    exact hs A B (hb _) (hb _) (hm a)
  choose y hy using each
  let c : SV t→C := Sum.elim b (Sum.elim (fun z => y z.1.1 z.1.2 z.2) g)
  refine ⟨c,?_,?_,hpal,fun _ _ => rfl⟩
  · apply (rr_append c _ _).2
    constructor
    · apply (rr_map Sum.inl c _).2
      change RelList b (known t)
      have hb (s : Bool) : RelList b (boundary t s) := by
        apply (read_boundary b hpal s).2
        simp only [hst,st,Fin.val_zero,Fin.val_last,Nat.not_lt_zero,ite_false]
        have hp : (if s then j else i).val<t := (if s then j else i).isLt
        refine ⟨rfl,by simp [hp],?_⟩
        intro a
        split <;> decide
      exact (rr_append b _ _).2 ⟨(rr_append b _ _).2
        ⟨by simp only [palettePairs,rr_cons,rr_nil,and_true,hpal]; decide,hb false⟩,hb true⟩
    · apply (rr_flat c _ _).2
      rintro ⟨s,a⟩ _
      apply (rr_append c _ _).2
      constructor
      · apply (rr_map (plant s a) c smallEdges).2
        rw [plant_col c s a hpal]
      exact (hy s a).1
      · intro e he
        obtain rfl := List.mem_singleton.mp he
        exact (hy s a).2
  · exact ⟨fun a => hmain 0 a,fun a => hmain 1 a,fun a => hmain 2 a,fun a => hmain 3 a⟩

abbrev Cell (t : ℕ) := Fin t × Fin t

def cellQ {t n : ℕ} (e : SV t ↪ Fin n) (u : Cell t) : Quad n :=
  (⟨![endpoint 0 u.1,endpoint 2 u.2,endpoint 1 u.1,endpoint 3 u.2],by
    intro a b h
    fin_cases a <;> fin_cases b
    all_goals try rfl
    all_goals
      have h := congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj h))
      exfalso
      exact (by decide : ¬ _) h⟩ : Fin 4 ↪ SV t).trans e

def swA {t n : ℕ} (e : SV t ↪ Fin n) (u : Cell t) : Pair n :=
  canon (e (endpoint 0 u.1)) (e (endpoint 2 u.2))

def swB {t n : ℕ} (e : SV t ↪ Fin n) (u : Cell t) : Pair n :=
  canon (e (endpoint 1 u.1)) (e (endpoint 3 u.2))

theorem switch_inj {t n : ℕ} (e : SV t ↪ Fin n) (α β : Fin 4) (hne : α≠β) :
    Function.Injective (fun u : Cell t => canon (e (endpoint α u.1)) (e (endpoint β u.2))) := by
  intro x y h
  rcases canon_inj h with h|h
  · exact Prod.ext (congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj (e.injective h.1))))
      (congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj (e.injective h.2))))
  · exact False.elim (hne (congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj (e.injective h.1)))))

theorem patterns_match {t : ℕ} (i j x y : Fin t) :
    ((rPattern i x=bPattern j y) ∧ (bPattern i x=rPattern j y)) →
    False ∨ (i=x ∧ j=y) ∨ (i<x ∧ y<j) ∨ (x<i ∧ j<y) := by
  rcases lt_trichotomy i.val x.val with h|h|h <;> rcases lt_trichotomy j.val y.val with g|g|g
  all_goals
    simp only [rPattern,bPattern] <;>
      have hi : i=x ↔ i.val=x.val := ⟨fun h => congrArg Fin.val h,Fin.ext⟩
    all_goals
      have hj : j=y ↔ j.val=y.val := ⟨fun h => congrArg Fin.val h,Fin.ext⟩
      have hil : i<x ↔ i.val<x.val := Iff.rfl
      have hir : x<i ↔ x.val<i.val := Iff.rfl
      have hjl : j<y ↔ j.val<y.val := Iff.rfl
      have hjr : y<j ↔ y.val<j.val := Iff.rfl
      rw [hi,hj,hil,hir,hjl,hjr]
      have hs (a b : ℕ) : a < b → a ≠ b ∧ ¬ b < a := fun h => ⟨h.ne,h.not_gt⟩
      simp_all (config := {maxDischargeDepth:=1}) [hs,Nat.lt_irrefl]

theorem match_selected {t : ℕ} (i j : Fin t) :
    rPattern i i=bPattern j j ∧ bPattern i i=rPattern j j := by
  simp [rPattern,bPattern]

theorem swap_else {t : ℕ} (i j x y : Fin t) (a b : Fin t→C)
    (h : (i,j)≠(x,y)) :
    (rPattern i x≠bPattern j y ∧ bPattern i x≠rPattern j y) ∨
      ((i<x ∧ y<j) ∨ (x<i ∧ j<y)) := by
  have iffE : rPattern i x=bPattern j y ↔ bPattern i x=rPattern j y := by
    rcases lt_trichotomy i.val x.val with h|h|h <;> rcases lt_trichotomy j.val y.val with g|g|g
    all_goals
      have hs (a b : ℕ) : a < b → a ≠ b ∧ ¬ b < a := fun h => ⟨h.ne,h.not_gt⟩
      simp_all [rPattern,bPattern,hs,Nat.lt_irrefl]
  by_cases he : rPattern i x=bPattern j y
  · rcases patterns_match i j x y ⟨he,iffE.mp he⟩ with hF|hE|hR|hR
    · exact hF.elim
    · exact (h (Prod.ext hE.1 hE.2)).elim
    · exact Or.inr (Or.inl hR)
    · exact Or.inr (Or.inr hR)
  · exact Or.inl ⟨he,fun h => he (iffE.mpr h)⟩
-/

abbrev Cell (t : ℕ) := Fin t × Fin t
abbrev Layout (t : ℕ) :=
  C ⊕ ((Bool × Bool × Fin (t+1)) ⊕ ((Fin 4 × Fin t) ⊕ (Bool × Fin t × Fin 5)))

def pa {t : ℕ} (c : C) : Layout t := .inl c
def st {t : ℕ} (s b : Bool) (i : Fin (t+1)) : Layout t := .inr (.inl (s,b,i))
def pt {t : ℕ} (a : Fin 4) (i : Fin t) : Layout t := .inr (.inr (.inl (a,i)))
def aux {t : ℕ} (s : Bool) (i : Fin t) (j : Fin 5) : Layout t := .inr (.inr (.inr (s,i,j)))

theorem layout_card (t : ℕ) : Fintype.card (Layout t) = 18*t+7 := by
  simp [Layout,Fintype.card_sum,Fintype.card_prod]
  ring

def upin {t : ℕ} (s : Bool) (i : Fin t) := pt (if s then 3 else 0) i
def vpin {t : ℕ} (s : Bool) (i : Fin t) := pt (if s then 2 else 1) i

def boundaryEdges (t : ℕ) (s : Bool) : List (Layout t × Layout t) :=
  [(st s false 0,pa 1),(st s false (Fin.last t),pa 0)] ++
  (List.finRange (t+1)).flatMap (fun i =>
    [(st s false i,pa 2),(st s true i,pa 2),(st s false i,st s true i)])

def siteEdges {t : ℕ} (s : Bool) (i : Fin t) : List (Layout t × Layout t) :=
  [(aux s i 0,pa 2),(upin s i,pa 2),(upin s i,aux s i 0),
   (vpin s i,pa 1),(aux s i 1,pa 0),(aux s i 0,vpin s i),
   (vpin s i,aux s i 1),(aux s i 1,aux s i 0),
   (aux s i 2,aux s i 3),(aux s i 3,aux s i 4),(aux s i 4,aux s i 2),
   (aux s i 2,st s false i.castSucc),(aux s i 3,st s true i.succ),(aux s i 4,aux s i 0)]

def anchorEdges (t : ℕ) : List (Layout t × Layout t) :=
  [(pa 0,pa 1),(pa 1,pa 2),(pa 2,pa 0)]

noncomputable def layoutEdges (t : ℕ) : List (Layout t × Layout t) :=
  ((anchorEdges t ++ boundaryEdges t false) ++ boundaryEdges t true) ++
  (Finset.univ : Finset (Bool×Fin t)).toList.flatMap (fun p => siteEdges p.1 p.2)

def PortEnd {t : ℕ} : Layout t → Prop
  | .inr (.inr (.inl _)) => True
  | _ => False

theorem noSwitch {t : ℕ} (e : Layout t × Layout t) (he : e ∈ layoutEdges t) :
    ¬ (PortEnd e.1 ∧ PortEnd e.2) := by
  have Hb (s : Bool) (e : Layout t×Layout t) (he : e∈boundaryEdges t s) :
      ¬ (PortEnd e.1 ∧ PortEnd e.2) := by
    rcases List.mem_append.mp he with h | h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> simp [PortEnd,st,pa]
    · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl <;> simp [PortEnd,st,pa]
  rcases List.mem_append.mp he with hk|hf
  · rcases List.mem_append.mp hk with hk|hk
    · rcases List.mem_append.mp hk with h|h
      · simp only [anchorEdges,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl <;> simp [PortEnd,pa]
      · exact Hb false e h
    · exact Hb true e hk
  · obtain ⟨⟨s,i⟩,_,hm⟩ := List.mem_flatMap.mp hf
    simp only [siteEdges,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [PortEnd,pa,st,pt,aux,upin,vpin]

theorem three_pair : ∀ a b : C, a≠b → ¬(a=2 ∧ b=2) := by decide +kernel

def StateOk {t : ℕ} (c : Layout t→C) (s : Bool) :=
  c (st s false 0)=0 ∧ c (st s false (Fin.last t))=1 ∧
    ∀ i, c (st s false i)≠2 ∧ c (st s true i)≠2 ∧ c (st s false i)≠c (st s true i)

theorem two_values : ∀ a : C, a≠2 → a=0 ∨ a=1 := by decide +kernel
theorem one_zero : ∀ a : C, a≠1 → a≠2 → a=0 := by decide +kernel
theorem one_one : ∀ a : C, a≠0 → a≠2 → a=1 := by decide +kernel
theorem otherBit : ∀ a b : C, a≠2 → b≠2 → a≠b → (a=1 → b=0) := by decide +kernel

theorem state_ok {t : ℕ} (c : Layout t→C) (s : Bool) (hpal : ∀ a, c (pa a)=a) :
    RelList c (boundaryEdges t s) ↔ StateOk c s := by
  unfold boundaryEdges StateOk
  rw [rr_append,rr_flat]
  simp only [rr_cons,rr_nil,and_true,hpal,List.mem_finRange]
  constructor
  · rintro ⟨⟨h0,hL⟩,h⟩
    exact ⟨one_zero _ h0 (h 0 trivial).1,one_one _ hL (h _ trivial).1,fun i => h i trivial⟩
  · rintro ⟨h0,hL,h⟩
    rw [h0,hL]
    exact ⟨⟨by decide,by decide⟩,fun i _ => h i⟩

def SiteOk (a u v w l r x y z : C) : Prop :=
  a≠2 ∧ u≠2 ∧ u≠a ∧ v≠1 ∧ w≠0 ∧ a≠v ∧ v≠w ∧ w≠a ∧ Tri l r a x y z

theorem site_read {t : ℕ} (c : Layout t→C) (s : Bool) (i : Fin t) (hpal : ∀ a, c (pa a)=a) :
    RelList c (siteEdges s i) ↔ SiteOk (c (aux s i 0)) (c (upin s i)) (c (vpin s i))
      (c (aux s i 1)) (c (st s false i.castSucc)) (c (st s true i.succ))
      (c (aux s i 2)) (c (aux s i 3)) (c (aux s i 4)) := by
  simp only [siteEdges,rr_cons,rr_nil,and_true,hpal,SiteOk,Tri]

theorem pins_when : ∀ a u v w : C, a≠2 → u≠2 → u≠a → v≠1 → w≠0 →
    a≠v → v≠w → w≠a → a=1 → u=0 ∧ v=0 := by decide +kernel

theorem trace_pick {t : ℕ} (f g a : Fin (t+1)→C)
    (h0 : f 0=0) (hL : f (Fin.last t)=1)
    (hb : ∀ i, f i≠2 ∧ g i≠2 ∧ f i≠g i)
    (ha : ∀ i : Fin t, a i.castSucc≠2 ∧ NAE (f i.castSucc) (g i.succ) (a i.castSucc)) :
    ∃ i : Fin t, a i.castSucc=1 := by
  classical
  have ex : ∃ k, ∃ j : Fin (t+1), j.val=k ∧ f j=1 := ⟨t,Fin.last t,rfl,hL⟩
  obtain ⟨j,hj,h1⟩ := Nat.find_spec ex
  have hpos : 0<j.val := by
    by_contra! hn
    have z : j=0 := Fin.ext (by simpa using hn)
    rw [z,h0] at h1
    exact (by decide : (0:C)≠1) h1
  let i : Fin t := ⟨j.val-1,by have := j.isLt; omega⟩
  have ej : i.succ=j := Fin.ext (by change j.val-1+1=j.val; omega)
  have he : f i.castSucc=0 := by
    rcases two_values _ (hb i.castSucc).1 with h|h
    · exact h
    · have hh := Nat.find_min' ex ⟨i.castSucc,rfl,h⟩
      change Nat.find ex ≤ j.val-1 at hh
      omega
  have hg : g i.succ=0 := otherBit _ _ (hb _).1 (hb _).2.1 (hb _).2.2 (ej.symm ▸ h1)
  rcases two_values _ (ha i).1 with h|h
  · exact ((ha i).2 ⟨he.trans hg.symm,hg.trans h.symm⟩).elim
  · exact ⟨i,h⟩

theorem layout_pick {t : ℕ} (c : Layout t→C) (hpal : ∀ a, c (pa a)=a)
    (hc : RelList c (layoutEdges t)) :
    ∃ i j : Fin t, c (pt 0 i)=0 ∧ c (pt 1 i)=0 ∧ c (pt 2 j)=0 ∧ c (pt 3 j)=0 := by
  have ⟨hB,hS⟩ := (rr_append c _ _).1 hc
  have ⟨hleft,hT⟩ := (rr_append c _ _).1 hB
  have ⟨_,hF⟩ := (rr_append c _ _).1 hleft
  have pick (s : Bool) : ∃ a, c (upin s a)=0 ∧ c (vpin s a)=0 := by
    have he := (state_ok c s hpal).1 (by cases s; exact hF; exact hT)
    let al (i : Fin (t+1)) :=
      if h : i.val<t then c (aux s ⟨i.val,h⟩ 0) else 0
    have al_eq (i : Fin t) : al i.castSucc=c (aux s i 0) := by
      simp [al,i.isLt]
    have hs (i : Fin t) := (site_read c s i hpal).1 ((rr_flat c _ _).1 hS (s,i) (by simp))
    obtain ⟨i,hi⟩ := trace_pick (fun i => c (st s false i)) (fun i => c (st s true i))
      al he.1 he.2.1 he.2.2 (fun i => by
        rw [al_eq]
        obtain ⟨ha,_,_,_,_,_,_,_,htri⟩ := hs i
        exact ⟨ha,(tri_exists _ _ _).1 ⟨_,_,_,htri⟩⟩)
    rw [al_eq] at hi
    obtain ⟨ha,hu,hu',hv,hw,hav,hvw,hwa,_⟩ := hs i
    exact ⟨i,pins_when _ _ _ _ ha hu hu' hv hw hav hvw hwa hi⟩
  obtain ⟨i,hi,hi'⟩ := pick false
  obtain ⟨j,hj,hj'⟩ := pick true
  exact ⟨i,j,hi,hi',hj',hj⟩

def selected {t : ℕ} (a i : Fin t) : C := if a=i then 1 else 0
def valOne {t : ℕ} (a i : Fin t) : C := if a=i then 0 else 1
def valTwo {t : ℕ} (a i : Fin t) : C := if a=i then 0 else 2
def endpointColor {t : ℕ} (i j : Fin t) (p : Fin 4 × Fin t) : C :=
  (![valOne p.2 i,valTwo p.2 i,valTwo p.2 j,valOne p.2 j] : Fin 4→C) p.1

def flag {t : ℕ} (i : Fin t) (d : Bool) (a : Fin (t+1)) : C :=
  if d then (if i.val<a.val then 0 else 1) else (if i.val<a.val then 1 else 0)

theorem flag_tri {t : ℕ} (j i : Fin t) :
    NAE (flag j false i.castSucc) (flag j true i.succ) (selected i j) := by
  rcases lt_trichotomy i.val j.val with h|h|h
  · have hi : i≠j := fun he => h.ne (congrArg Fin.val he)
    have h₀ : ¬ j.val < i.val := by omega
    have h₁ : ¬ (j.val < i.val+1) := by omega
    simp [flag,selected,h₀,h₁,hi,NAE]
  · have h₀ : ¬ j.val < i.val := by omega
    have h₁ : j.val < i.val+1 := by omega
    simp [flag,selected,h₀,h₁,Fin.ext h,NAE]
  · have hi : i≠j := fun he => h.ne (congrArg Fin.val he).symm
    have h₁ : j.val < i.val+1 := by omega
    simp [flag,selected,h,h₁,hi,NAE]

theorem layout_make {t : ℕ} (i j : Fin t) :
    ∃ c : Layout t→C, RelList c (layoutEdges t) ∧ ∀ a b, c (pt a b)=endpointColor i j (a,b) := by
  classical
  let p (s : Bool) := if s then j else i
  have ht (s : Bool) (a : Fin t) :=
    (tri_exists _ _ _).2 (flag_tri (p s) a)
  choose x y z hz using ht
  let c : Layout t→C :=
    Sum.elim id (Sum.elim (fun a => flag (p a.1) a.2.1 a.2.2) (Sum.elim (endpointColor i j) (fun q =>
      (![selected q.2.1 (p q.1),if q.2.1=p q.1 then 2 else 1,x q.1 q.2.1,
        y q.1 q.2.1,z q.1 q.2.1] : Fin 5→C) q.2.2)))
  have hpal (a : C) : c (pa a)=a := rfl
  have hBound (s : Bool) : RelList c (boundaryEdges t s) := by
    apply (state_ok c s hpal).2
    have hp : (p s).val<t := (p s).isLt
    refine ⟨by change flag (p s) false 0=0; simp [flag],
      by change flag (p s) false (Fin.last t)=1; simp [flag,hp],?_⟩
    intro k
    change flag (p s) false k≠2 ∧ flag (p s) true k≠2 ∧ flag (p s) false k≠flag (p s) true k
    by_cases hh : (p s).val<k.val <;> simp [flag,hh] <;> decide
  have hSite (s : Bool) (a : Fin t) : RelList c (siteEdges s a) := by
    apply (site_read c s a hpal).2
    have hU : c (upin s a)=valOne a (p s) := by cases s <;> rfl
    have hV : c (vpin s a)=valTwo a (p s) := by cases s <;> rfl
    rw [hU,hV]
    change SiteOk (selected a (p s)) (valOne a (p s)) (valTwo a (p s))
      (if a=p s then 2 else 1) (flag (p s) false a.castSucc) (flag (p s) true a.succ)
      (x s a) (y s a) (z s a)
    have hval := hz s a
    by_cases h : a=p s
    · simp only [SiteOk,selected,ite_eq_left h,valOne,valTwo]
      refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
      simpa only [selected,ite_eq_left h] using hval
    · simp only [SiteOk,selected,ite_eq_right h,valOne,valTwo]
      refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
      simpa only [selected,ite_eq_right h] using hval
  refine ⟨c,(rr_append c _ _).2 ⟨?_,(rr_flat c _ _).2 (fun s _ => hSite s.1 s.2)⟩,fun _ _ => rfl⟩
  apply (rr_append c _ _).2
  refine ⟨(rr_append c _ _).2 ⟨?_,hBound false⟩,hBound true⟩
  simp only [anchorEdges,rr_cons,rr_nil,and_true,hpal]
  decide

theorem end_sep {t : ℕ} {a b : Fin 4} {i j : Fin t} (h : pt a i=pt b j) : a=b ∧ i=j := by
  have h := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

def cellQ {t n : ℕ} (e : Layout t ↪ Fin n) (u : Cell t) : Quad n :=
  (⟨![pt 0 u.1,pt 2 u.2,pt 1 u.1,pt 3 u.2],by
    intro a b h
    fin_cases a <;> fin_cases b
    all_goals try rfl
    all_goals
      exfalso
      have hv := (end_sep h).1
      exact (by decide : ¬ _) hv⟩ : Fin 4 ↪ Layout t).trans e

def cross {t n : ℕ} (e : Layout t ↪ Fin n) (a b : Fin 4) (u : Cell t) : Pair n :=
  canon (e (pt a u.1)) (e (pt b u.2))

theorem cross_inj {t n : ℕ} (e : Layout t ↪ Fin n) (a b : Fin 4) (hab : a≠b) :
    Function.Injective (cross e a b) := by
  intro x y h
  rcases canon_inj h with h|h
  · exact Prod.ext (end_sep (e.injective h.1)).2 (end_sep (e.injective h.2)).2
  · exact False.elim (hab (end_sep (e.injective h.1)).1)

def proper {n : ℕ} (E : Finset (Pair n)) :=
  ∃ c : Fin n→C, ∀ p∈E, c p.1≠c p.2

theorem canon_proper {n : ℕ} (c : Fin n→C) (a b : Fin n) :
    c (canon a b).1 ≠ c (canon a b).2 ↔ c a≠c b := by
  rcases le_total a b with h|h
  · simp [canon,min_eq_left h,max_eq_right h]
  · simp [canon,min_eq_right h,max_eq_left h,ne_comm]

noncomputable def fixed {t n : ℕ} (e : Layout t ↪ Fin n) : Finset (Pair n) :=
  ((layoutEdges t).map (fun p => canon (e p.1) (e p.2))).toFinset

theorem fixed_read {t n : ℕ} (e : Layout t ↪ Fin n) (c : Fin n→C) :
    (∀ p∈fixed e, c p.1≠c p.2) ↔ RelList (c ∘ e) (layoutEdges t) := by
  constructor
  · intro h p hp
    apply (canon_proper c _ _).1
    exact h _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩))
  · intro h p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact (canon_proper c _ _).2 (h q hq)

theorem fixed_disjoint {t n : ℕ} (e : Layout t ↪ Fin n) (a b : Fin 4) (u : Cell t) :
    cross e a b u ∉ fixed e := by
  intro h
  obtain ⟨p,hp,he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  rcases canon_inj he with h|h
  · apply noSwitch p hp
    rw [e.injective h.1,e.injective h.2]
    exact ⟨trivial,trivial⟩
  · apply noSwitch p hp
    rw [e.injective h.1,e.injective h.2]
    exact ⟨trivial,trivial⟩

theorem fixed_pairs {t n : ℕ} (e : Layout t ↪ Fin n) (ht : 0<t) :
    fixed e⊆pairs n := by
  obtain ⟨c,hc,_⟩ := layout_make (⟨0,ht⟩ : Fin t) ⟨0,ht⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  exact canon_mem (fun he => hc q hq (congrArg c (e.injective he)))

theorem normalize {t : ℕ} (c : Layout t→C) (h : RelList c (layoutEdges t)) :
    ∃ ρ : Equiv.Perm C, ∀ a, ρ (c (pa a))=a := by
  have hp := ((rr_append c _ _).1 ((rr_append c _ _).1 ((rr_append c _ _).1 h).1).1).1
  have hn : c (pa 0)≠c (pa 1) ∧ c (pa 1)≠c (pa 2) ∧ c (pa 2)≠c (pa 0) := by
    simpa only [anchorEdges,rr_cons,rr_nil,and_true] using hp
  let f (a : C) := c (pa a)
  have hi : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b
    all_goals first
      | rfl
      | exact (hn.1 h).elim
      | exact (hn.1 h.symm).elim
      | exact (hn.2.1 h).elim
      | exact (hn.2.1 h.symm).elim
      | exact (hn.2.2 h).elim
      | exact (hn.2.2 h.symm).elim
  let ρ := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
  exact ⟨ρ.symm,fun a => ρ.symm_apply_apply a⟩

theorem port_compare {t : ℕ} (a b i j : Fin t) :
    (valOne a i=valTwo b j ↔ a=i ∧ b=j) ∧ (valTwo a i=valOne b j ↔ a=i ∧ b=j) := by
  by_cases ha : a=i <;> by_cases hb : b=j <;> simp [valOne,valTwo,ha,hb] <;> decide

noncomputable def blocked {t n d : ℕ} (e : Layout t ↪ Fin n) (label : Fin d ↪ Cell t) :
    Finset (Pair n) := by
  classical
  exact (univ.filter (fun u => u∉Set.range label)).image (cross e 0 2)

noncomputable def background {t n d : ℕ} (e : Layout t ↪ Fin n) (label : Fin d ↪ Cell t) :
    Finset (Pair n) := fixed e ∪ blocked e label

theorem not_cross {t n : ℕ} (e : Layout t ↪ Fin n) (u v : Cell t) :
    cross e 0 2 u≠cross e 1 3 v := by
  intro h
  rcases canon_inj h with h|h
  · exact (by decide : (0:Fin 4)≠1) (end_sep (e.injective h.1)).1
  · exact (by decide : (0:Fin 4)≠3) (end_sep (e.injective h.1)).1

theorem cross_valid {t n : ℕ} (e : Layout t ↪ Fin n) (a b : Fin 4) (hab : a≠b) (p : Cell t) :
    cross e a b p∈pairs n := canon_mem (fun h => hab (end_sep (e.injective h)).1)

theorem background_valid {t n d : ℕ} (e : Layout t ↪ Fin n) (label : Fin d ↪ Cell t) (ht : 0<t) :
    background e label ⊆ pairs n := by
  intro a ha
  rcases mem_union.mp ha with h|h
  · exact fixed_pairs e ht h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact cross_valid e 0 2 (by decide) i

theorem background_disjoint {t n d : ℕ} (e : Layout t ↪ Fin n) (label : Fin d ↪ Cell t) (j : Fin d) :
    cross e 0 2 (label j) ∉ background e label ∧ cross e 1 3 (label j) ∉ background e label := by
  classical
  constructor <;> intro h
  · rcases mem_union.mp h with h|h
    · exact fixed_disjoint e 0 2 _ h
    · obtain ⟨i,hi,he⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2 ⟨j,(cross_inj e 0 2 (by decide) he).symm⟩
  · rcases mem_union.mp h with h|h
    · exact fixed_disjoint e 1 3 _ h
    · obtain ⟨i,_,he⟩ := mem_image.mp h
      exact not_cross e i _ he

theorem selector {t n d : ℕ} (e : Layout t ↪ Fin n) (label : Fin d ↪ Cell t)
    (X Y : Finset (Fin d)) :
    proper (background e label ∪ X.image (fun i => cross e 0 2 (label i)) ∪ Y.image (fun i => cross e 1 3 (label i))) ↔
      ∃ i, i∉X ∧ i∉Y := by
  classical
  constructor
  · rintro ⟨c,hc⟩
    have hF := (fixed_read e c).1 (fun p hp => hc p (mem_union_left _ (mem_union_left _ (mem_union_left _ hp))))
    obtain ⟨ρ,hρ⟩ := normalize (c ∘ e) hF
    let b := ρ ∘ c ∘ e
    have hL : RelList b (layoutEdges t) := fun p hp h => hF p hp (ρ.injective h)
    obtain ⟨i,j,ha,hb,hd,hE⟩ := layout_pick b hρ hL
    have absX : ∀ k∈X, label k ≠ (i,j) := by
      intro k hk he
      have hm : cross e 0 2 (label k) ∈ X.image (fun i => cross e 0 2 (label i)) :=
        mem_image_of_mem _ hk
      have hn := (canon_proper c _ _).1 (hc _ (mem_union_left _ (mem_union_right _ hm)))
      apply hn
      rw [he]
      exact ρ.injective (ha.trans hd.symm)
    have absY : ∀ k∈Y, label k ≠ (i,j) := by
      intro k hk he
      have hm : cross e 1 3 (label k) ∈ Y.image (fun i => cross e 1 3 (label i)) :=
        mem_image_of_mem _ hk
      have hn := (canon_proper c _ _).1 (hc _ (mem_union_right _ hm))
      apply hn
      rw [he]
      exact ρ.injective (hb.trans hE.symm)
    by_cases hh : ∃ k, label k=(i,j)
    · obtain ⟨k,hk⟩ := hh
      exact ⟨k,fun h => absX k h hk,fun h => absY k h hk⟩
    · have hm : cross e 0 2 (i,j) ∈ blocked e label := mem_image.mpr
        ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩
      have hcontra := (canon_proper c _ _).1
        (hc _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hm))))
      exact (hcontra (ρ.injective (ha.trans hd.symm))).elim
  · rintro ⟨i,hi,hj⟩
    obtain ⟨c,hc,hE⟩ := layout_make (label i).1 (label i).2
    let g (z : Fin n) : C := if h : ∃ a, e a=z then c (Classical.choose h) else 0
    have ext (z : Layout t) : g (e z)=c z := by
      have h : ∃ a, e a=e z := ⟨z,rfl⟩
      simp only [g,dif_pos h]
      rw [e.injective (Classical.choose_spec h)]
    refine ⟨g,?_⟩
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · rcases mem_union.mp hp with hp|hp
      · rcases mem_union.mp hp with hp|hp
        · apply (fixed_read e g).2 _ p hp
          intro u hu
          rw [Function.comp_apply,Function.comp_apply,ext,ext]
          exact hc u hu
        · obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
          apply (canon_proper g _ _).2
          rw [ext,ext,hE,hE]
          intro h
          have he := (port_compare k.1 k.2 (label i).1 (label i).2).1.mp h
          exact (mem_filter.mp hk).2 ⟨i,Prod.ext he.1.symm he.2.symm⟩
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
        apply (canon_proper g _ _).2
        rw [ext,ext,hE,hE]
        intro h
        have he := (port_compare (label k).1 (label k).2 (label i).1 (label i).2).1.mp h
        exact hi (label.injective (Prod.ext he.1 he.2) ▸ hk)
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
      apply (canon_proper g _ _).2
      rw [ext,ext,hE,hE]
      intro h
      have he := (port_compare (label k).1 (label k).2 (label i).1 (label i).2).2.mp h
      exact hj (label.injective (Prod.ext he.1 he.2) ▸ hk)

theorem exp_bound {n d k : ℕ} (R B F : Finset (Pair n)) (a b : Fin d ↪ Pair n)
    (ha : ∀ i, a i∈R) (hb : ∀ i, b i∈B)
    (hS : ∀ X Y : Finset (Fin d), proper (F∪X.image a∪Y.image b) ↔ ∃ i, i∉X ∧ i∉Y)
    (L M : Fin k → Finset (Pair n)→Prop)
    (h : ∀ X⊆R, ∀ Y⊆B, (¬proper (X∪Y)) ↔ ∃ z, L z X ∧ M z Y)
    (part : R ∪ B = pairs n) (hF : F ⊆ pairs n) :
    2^d ≤ k := by
  classical
  let A := F∩R
  let D := F∩B
  have hFD : A∪D=F := by
    ext p
    simp only [A,D,mem_union,mem_inter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hp
      have hh : p∈R∪B := part.symm ▸ hF hp
      exact (mem_union.mp hh).elim (fun h => Or.inl ⟨hp,h⟩) (fun h => Or.inr ⟨hp,h⟩)
  let X (U : Finset (Fin d)) := A ∪ U.image a
  let Y (U : Finset (Fin d)) := D ∪ (univ\U).image b
  have hX (U : Finset (Fin d)) : X U ⊆ R := by
    exact union_subset inter_subset_right (by intro p hp; obtain ⟨i,_,rfl⟩ := mem_image.mp hp; exact ha i)
  have hY (U : Finset (Fin d)) : Y U ⊆ B := by
    exact union_subset inter_subset_right (by intro p hp; obtain ⟨i,_,rfl⟩ := mem_image.mp hp; exact hb i)
  have hXY (U V : Finset (Fin d)) : X U∪Y V = F∪U.image a∪(univ\V).image b := by
    rw [← hFD]
    simp only [X,Y,union_assoc,union_left_comm,union_comm]
  have hit (U : Finset (Fin d)) : ∃ j, L j (X U) ∧ M j (Y U) := by
    apply (h _ (hX U) _ (hY U)).mp
    rw [hXY,hS]
    rintro ⟨i,hi,he⟩
    exact he (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
  choose f hf using hit
  have inj : Function.Injective f := by
    intro U V hEq
    apply le_antisymm
    · intro i hi
      by_contra hn
      have bad := (h _ (hX V) _ (hY U)).2 ⟨f U,by rw [hEq]; exact (hf V).1,(hf U).2⟩
      apply bad
      rw [hXY,hS]
      exact ⟨i,hn,fun he => (mem_sdiff.mp he).2 hi⟩
    · intro i hi
      by_contra hn
      have bad := (h _ (hX U) _ (hY V)).2 ⟨f V,by rw [← hEq]; exact (hf U).1,(hf V).2⟩
      apply bad
      rw [hXY,hS]
      exact ⟨i,hn,fun he => (mem_sdiff.mp he).2 hi⟩
  simpa using Fintype.card_le_of_injective f inj

theorem solve (n : ℕ) (hn : 256≤n) (red : Finset (Pair n)) (hred : red⊆pairs n)
    (hR : (pairs n).card≤3*red.card) (hB : (pairs n).card≤3*(pairs n\red).card) :
    ∃ d : ℕ, (n/16)^2 ≤ 16*d ∧
      (∃ (a b : Fin d ↪ Pair n) (F : Finset (Pair n)), F⊆pairs n ∧
        (∀ i, a i∈red ∧ b i∈pairs n\red ∧ a i∉F ∧ b i∉F) ∧
        ∀ X Y : Finset (Fin d), proper (F∪X.image a∪Y.image b) ↔ ∃ i, i∉X ∧ i∉Y) ∧
      ∀ (k : ℕ) (L R : Fin k → Finset (Pair n)→Prop),
        (∀ X⊆red, ∀ Y⊆pairs n\red, (¬proper (X∪Y)) ↔ ∃ i, L i X ∧ R i Y) → 2^d≤k := by
  classical
  let t := (n-7)/18
  have hT : 18*t+7 ≤ n := by dsimp [t]; omega
  have ht : 0<t := by dsimp [t]; omega
  let e0 : Layout t ↪ Fin n := ⟨fun a => ⟨(Fintype.equivFin (Layout t) a).val,
    (Fintype.equivFin (Layout t) a).isLt.trans_le (by rw [layout_card]; exact hT)⟩,
    fun u v h => (Fintype.equivFin (Layout t)).injective (Fin.ext (congrArg (fun u : Fin n => u.val) h))⟩
  let blue := pairs n\red
  have hblue : blue⊆pairs n := sdiff_subset
  have hS : red.card+blue.card=(pairs n).card := by
    have he := card_sdiff_add_card_eq_card hred
    change blue.card+red.card=(pairs n).card at he
    omega
  let goodSet := goodQuads red blue
  have hg : Fintype.card (Quad n)≤8*goodSet.card :=
    dense_quads hn red blue hred hblue hR hB hS
  obtain ⟨σ,hσ⟩ := find_layout goodSet hg (cellQ e0)
  let e := e0.trans σ.toEmbedding
  let B := overlap goodSet (cellQ e0) σ
  let d := B.card
  let ea : Fin d ≃ ↥B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let label : Fin d ↪ Cell t := ⟨fun i => (ea i).val,fun i j h => ea.injective (Subtype.ext h)⟩
  let ar : Fin d ↪ Pair n := label.trans ⟨cross e 0 2,cross_inj e 0 2 (by decide)⟩
  let ab : Fin d ↪ Pair n := label.trans ⟨cross e 1 3,cross_inj e 1 3 (by decide)⟩
  have hHit (i : Fin d) : ar i∈red ∧ ab i∈blue := by
    have H : label i ∈ B := (ea i).property
    have hm : act σ (cellQ e0 (label i)) ∈ goodSet := (mem_filter.mp H).2
    have hc := (mem_filter.mp hm).2
    exact hc
  have hS : ∀ X Y : Finset (Fin d),
    proper (background e label∪X.image ar∪Y.image ab) ↔ ∃ i, i∉X ∧ i∉Y := selector e label
  have hP : red∪blue = pairs n := union_sdiff_of_subset hred
  have hF := background_valid e label ht
  refine ⟨d,?_,⟨ar,ab,background e label,hF,fun i =>
    ⟨(hHit i).1,(hHit i).2,(background_disjoint e label i).1,(background_disjoint e label i).2⟩,hS⟩,?_⟩
  · have hA : 3*(n/16) ≤ 4*t := by dsimp [t]; omega
    have he := Nat.mul_le_mul hA hA
    have hf : (n/16)^2 ≤ 2*(t*t) := by nlinarith
    have hh : t*t ≤ 8*d := hσ
    omega
  · intro k L R h
    exact exp_bound red blue (background e label) ar ab (fun i => (hHit i).1) (fun i => (hHit i).2)
      hS L R h hP hF

end PEqualNP.Outside.L_lib_2797_aux

theorem PEqualNP.Outside.L_lib_2797 :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n : Nat, 256 ≤ n →
  let V := Fin n
  let pairs := (Finset.univ : Finset (V × V)).filter (fun e => e.1 < e.2)
  let proper := fun E : Finset (V × V) =>
    ∃ c : V → Fin 3, ∀ p ∈ E, c p.1 ≠ c p.2
  ∀ red : Finset (V × V), red ⊆ pairs →
    let blue := pairs \ red
    pairs.card ≤ 3*red.card → pairs.card ≤ 3*blue.card →
    ∃ d : Nat, (n/16)^2 ≤ 16*d ∧
      (∃ (a b : Fin d ↪ V × V) (fixed : Finset (V × V)), fixed ⊆ pairs ∧
        (∀ i, a i ∈ red ∧ b i ∈ blue ∧ a i ∉ fixed ∧ b i ∉ fixed) ∧
        ∀ X Y : Finset (Fin d),
          proper (fixed ∪ X.image (fun i => a i) ∪ Y.image (fun i => b i)) ↔
          ∃ i, i ∉ X ∧ i ∉ Y) ∧
      ∀ (k : Nat) (L R : Fin k → Finset (V × V) → Prop),
        (∀ X ⊆ red, ∀ Y ⊆ blue, (¬ proper (X ∪ Y)) ↔ ∃ i, L i X ∧ R i Y) →
        2^d ≤ k := by
  intro n hn V pairs proper red hR blue hR2 hB2
  have hh : pairs = PEqualNP.Outside.L_lib_2797_aux.pairs n := by
    ext p
    simp [pairs,PEqualNP.Outside.L_lib_2797_aux.pairs]
  have hs (X Y : Finset (V×V)) (D E : DecidableEq (V×V)) :
      @SDiff.sdiff _ (@Finset.instSDiff (V×V) D) X Y =
        @SDiff.sdiff _ (@Finset.instSDiff (V×V) E) X Y := by
    rw [Subsingleton.elim D E]
  have hb : blue = PEqualNP.Outside.L_lib_2797_aux.pairs n \ red := by
    rw [← hh]
    exact hs pairs red _ _
  have h := PEqualNP.Outside.L_lib_2797_aux.solve n hn red
    (by rw [← hh]; exact hR) (by rw [← hh]; exact hR2) (by rw [← hh,← hb] at *; exact hB2)
  have hp (F : Finset (V×V)) : proper F ↔ PEqualNP.Outside.L_lib_2797_aux.proper F := Iff.rfl
  let D0 : DecidableEq (V×V) :=
    @instDecidableEqProd V V (instDecidableEqFin n) (instDecidableEqFin n)
  have hun (X Y : Finset (V×V)) (D : DecidableEq (V×V)) :
      @Max.max (Finset (V×V)) (@Finset.instMax (V×V) D) X Y =
        @Max.max (Finset (V×V)) (@Finset.instMax (V×V) D0) X Y := by
    rw [Subsingleton.elim D D0]
  have him {d : ℕ} (X : Finset (Fin d)) (a : Fin d→V×V) (D : DecidableEq (V×V)) :
      @Finset.image (Fin d) (V×V) D a X = @Finset.image (Fin d) (V×V) D0 a X := by
    rw [Subsingleton.elim D D0]
  simp only [hp,hun,him]
  change ∃ d : ℕ, (n/16)^2≤16*d ∧ _
  obtain ⟨d,hD,hSwitch,hRect⟩ := h
  obtain ⟨a,b,F,hF,hAB,hS⟩ := hSwitch
  refine ⟨d,hD,?_,?_⟩
  · refine ⟨a,b,F,by rw [hh]; exact hF,?_,?_⟩
    · intro i
      obtain ⟨ha,hs,ha',hb'⟩ := hAB i
      exact ⟨ha,by rw [hb]; exact hs,ha',hb'⟩
    · intro X Y
      simpa only [hp,hun,him] using hS X Y
  · intro k L R h0
    apply hRect k L R
    intro X hX Y hY
    have hY' : Y⊆blue := by rw [hb]; exact hY
    simpa only [hp,hun] using h0 X hX Y hY'
