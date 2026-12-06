import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2380_aux
attribute [local instance] Classical.propDecidable Classical.decEq
universe u v
variable {I : Type u} {A : Type v} (P : A → Prop)
abbrev Clean (I : Type u) {A : Type v} (P : A → Prop) := I → {a : A // ¬ P a}
abbrev Point (I : Type u) {A : Type v} (P : A → Prop) :=
  Σ i : I, {a : A // P a} × Clean {j : I // j ≠ i} P

def cleanWord (f : Clean I P) (i : I) : A := (f i).val
noncomputable def pointWord (t : Point I P) (j : I) : A :=
  if h:j=t.1 then t.2.1.val else (t.2.2 ⟨j,h⟩).val

theorem pointFlag (t : Point I P) (i : I) : P (pointWord P t i) ↔ i=t.1 := by
  by_cases h:i=t.1
  · simp [pointWord,h,t.2.1.property]
  · simp [pointWord,h,(t.2.2 ⟨i,h⟩).property]

theorem point_inj : Function.Injective (pointWord (I:=I) P) := by
  rintro ⟨i,⟨a,f⟩⟩ ⟨j,⟨b,g⟩⟩ eq
  have atI := (pointFlag P (⟨i,a,f⟩ : Point I P) i).mpr rfl
  rw [eq] at atI
  have same := (pointFlag P (⟨j,b,g⟩ : Point I P) i).mp atI
  change i=j at same
  subst j
  have heads : a=b := Subtype.ext (by simpa [pointWord] using congrFun eq i)
  have tails : f=g := by
    funext q
    apply Subtype.ext
    simpa [pointWord,q.property] using congrFun eq q.val
  subst b; subst g; rfl

abbrev UniqueWord (I : Type u) {A : Type v} (P : A → Prop) := {f : I → A // ∃! i, P (f i)}

noncomputable def pointEquiv : Point I P ≃ UniqueWord I P := by
  classical
  let F (t : Point I P) : UniqueWord I P :=
    ⟨pointWord P t,t.1,(pointFlag P t t.1).mpr rfl,fun j h=>(pointFlag P t j).mp h⟩
  apply Equiv.ofBijective F
  constructor
  · intro x y h; exact point_inj P (congrArg Subtype.val h)
  · rintro ⟨f,i,hi,hu⟩
    let t : Point I P := ⟨i,⟨f i,hi⟩,fun j=>⟨f j,fun h=>j.property (hu j h)⟩⟩
    refine ⟨t,Subtype.ext ?_⟩
    funext j
    by_cases h:j=i
    · subst j; simp [F,t,pointWord]
    · simp [F,t,pointWord,h]

theorem oneCount [Fintype I] [Fintype A] :
    Fintype.card (UniqueWord I P) = Fintype.card I * Fintype.card {a : A // P a} *
      Fintype.card {a : A // ¬ P a} ^ (Fintype.card I - 1) := by
  classical
  rw [←Fintype.card_congr (pointEquiv (I:=I) P)]
  simp only [Point,Fintype.card_sigma,Fintype.card_prod,Clean,Fintype.card_fun]
  have sub (i : I) : Fintype.card {j : I // j ≠ i} = Fintype.card I - 1 := by
    simpa only [Fintype.card_unique] using Fintype.card_subtype_compl (fun j : I => j=i)
  simp [sub,Nat.mul_assoc]

end PEqualNP.Outside.L_lib_2380_aux


namespace PEqualNP.Outside.L_lib_2380_aux
attribute [local instance] Classical.propDecidable Classical.decEq
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

private def zeroes (P : A → Prop) := Finset.univ.filter (fun f : I → A=>∀i,¬P (f i))
private def ones (P : A → Prop) := Finset.univ.filter (fun f : I → A=>∃!i,P (f i))

private theorem zeroPrice (P : A → Prop) : (zeroes (I:=I) P).card=Fintype.card {a : A // ¬P a} ^ Fintype.card I := by
  classical
  let e : ↥(zeroes (I:=I) P) ≃ (I → {a : A // ¬P a}) :=
    { toFun := fun f i=>⟨f.val i,(Finset.mem_filter.mp f.property).2 i⟩
      invFun := fun g=>⟨fun i=>(g i).val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i=>(g i).property⟩⟩
      left_inv := by intro f; rfl
      right_inv := by intro g; rfl }
  simpa [Fintype.card_fun] using Fintype.card_congr e

private theorem onePrice (P : A → Prop) : (ones (I:=I) P).card=Fintype.card I * Fintype.card {a : A // P a} *
      Fintype.card {a : A // ¬P a} ^ (Fintype.card I-1) := by
  simpa [ones,UniqueWord,Fintype.card_subtype] using oneCount (I:=I) P

def atMostPair (P : A → Prop) (Q : B → Prop) (w : (I → A) × (I → B)) :=
  (Finset.univ.filter (fun e : I⊕I=>Sum.elim (fun i=>P (w.1 i)) (fun j=>Q (w.2 j)) e)).card≤1

theorem profilePrice (P : A → Prop) (Q : B → Prop) :
   let q := Fintype.card I
   let bl := Fintype.card {a : A // P a}
   let br := Fintype.card {a : B // Q a}
   let gl := Fintype.card {a : A // ¬P a}
   let gr := Fintype.card {a : B // ¬Q a}
   (Finset.univ.filter (atMostPair (I:=I) P Q)).card =
      gl^q*gr^q + q*bl*gl^(q-1)*gr^q + q*br*gl^q*gr^(q-1) := by
  classical
  intro q bl br gl gr
  let l0:=zeroes (I:=I) P
  let l1:=ones (I:=I) P
  let r0:=zeroes (I:=I) Q
  let r1:=ones (I:=I) Q
  have disjL : Disjoint l0 l1 := by
    apply Finset.disjoint_left.mpr
    intro f hf h
    obtain ⟨i,hi,_⟩:=(Finset.mem_filter.mp h).2
    exact (Finset.mem_filter.mp hf).2 i hi
  have disjR : Disjoint r0 r1 := by
    apply Finset.disjoint_left.mpr
    intro f hf h
    obtain ⟨i,hi,_⟩:=(Finset.mem_filter.mp h).2
    exact (Finset.mem_filter.mp hf).2 i hi
  have price : Finset.univ.filter (atMostPair (I:=I) P Q)=
      ((l0 ×ˢ r0) ∪ (l1 ×ˢ r0)) ∪ (l0 ×ˢ r1) := by
    ext ⟨f,g⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_product]
    let test : I⊕I → Prop := Sum.elim (fun i=>P (f i)) (fun j=>Q (g j))
    have c : atMostPair P Q (f,g) ↔ ∀j k,test j→test k→j=k := by
      simp only [atMostPair,Finset.card_le_one,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro h j k hj hk; exact h j hj k hk
      · intro h j hj k hk; exact h j k hj hk
    rw [c]
    simp only [l0,r0,l1,r1,zeroes,ones,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      by_cases pl : ∃i,P (f i)
      · obtain ⟨i,hi⟩:=pl
        exact Or.inl (Or.inr ⟨⟨i,hi,fun j hj=>Sum.inl.inj (h (.inl j) (.inl i) hj hi)⟩,
          fun j hj=>Sum.noConfusion (h (.inl i) (.inr j) hi hj)⟩)
      · have l : ∀i,¬P (f i) := fun i hi=>pl ⟨i,hi⟩
        by_cases pr : ∃j,Q (g j)
        · obtain ⟨j,hj⟩:=pr
          exact Or.inr ⟨l,j,hj,fun i hi=>Sum.inr.inj (h (.inr i) (.inr j) hi hj)⟩
        · exact Or.inl (Or.inl ⟨l,fun j hj=>pr ⟨j,hj⟩⟩)
    · rintro ((⟨l,r⟩|⟨⟨i,hi,hu⟩,r⟩)|⟨l,⟨j,hj,hu⟩⟩) (a|a) (b|b) ha hb <;>
        first | exact (l _ ha).elim | exact (l _ hb).elim | exact (r _ ha).elim | exact (r _ hb).elim |
              exact congrArg Sum.inl ((hu _ ha).trans (hu _ hb).symm) |
              exact congrArg Sum.inr ((hu _ ha).trans (hu _ hb).symm)
  have d1 : Disjoint (l0 ×ˢ r0) (l1 ×ˢ r0) := by
    apply Finset.disjoint_left.mpr
    exact fun _ a b=>Finset.disjoint_left.mp disjL (Finset.mem_product.mp a).1 (Finset.mem_product.mp b).1
  have d2 : Disjoint ((l0 ×ˢ r0) ∪ (l1 ×ˢ r0)) (l0 ×ˢ r1) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_union.mp hx with h|h <;> exact Finset.disjoint_left.mp disjR (Finset.mem_product.mp h).2 (Finset.mem_product.mp hy).2
  rw [price,Finset.card_union_of_disjoint d2,Finset.card_union_of_disjoint d1]
  simp only [Finset.card_product,l0,l1,r0,r1,zeroPrice,onePrice,q,bl,br,gl,gr]
  ring

end PEqualNP.Outside.L_lib_2380_aux
