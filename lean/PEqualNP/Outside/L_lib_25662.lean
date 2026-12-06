import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25662_aux

open Finset
open scoped BigOperators

section matching

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α]

def N (U : α → Finset β) (A : Finset α) := A.biUnion U
def Indep (U : α → Finset β) (A : Finset α) := ∀ B ⊆ A, B.card ≤ (N U B).card
def Maximal (U : α → Finset β) (A I : Finset α) :=
  I ⊆ A ∧ Indep U I ∧ ∀ J ⊆ A, Indep U J → J.card ≤ I.card

theorem mem_N {U : α → Finset β} {A : Finset α} {v : β} :
    v∈N U A ↔ ∃ a∈A, v∈U a := mem_biUnion

theorem mono_N {U : α → Finset β} {A B : Finset α} (h : A⊆B) : N U A⊆N U B := by
  intro v hv
  obtain ⟨a,ha,hv⟩ := mem_N.mp hv
  exact mem_N.mpr ⟨a,h ha,hv⟩

theorem union_N (U : α → Finset β) (A B : Finset α) :
    N U (A∪B)=N U A∪N U B := by
  ext v
  simp only [mem_N,mem_union]
  constructor
  · rintro ⟨a,ha|ha,hv⟩
    · exact Or.inl ⟨a,ha,hv⟩
    · exact Or.inr ⟨a,ha,hv⟩
  · rintro (⟨a,ha,hv⟩ | ⟨a,ha,hv⟩)
    · exact ⟨a,Or.inl ha,hv⟩
    · exact ⟨a,Or.inr ha,hv⟩

theorem insert_N (U : α → Finset β) (a : α) (A : Finset α) :
    N U (insert a A)=U a∪N U A := by
  rw [← singleton_union,union_N]
  simp [N]

theorem down {U : α → Finset β} {A B : Finset α} (he : A⊆B) (h : Indep U B) : Indep U A :=
  fun C hc => h C (hc.trans he)

theorem indep_iff (U : α → Finset β) (A : Finset α) :
    Indep U A ↔ ∃ f : A → β, Function.Injective f ∧ ∀ a, f a∈U a.val := by
  rw [← all_card_le_biUnion_card_iff_existsInjective' (fun a : A => U a.val)]
  constructor
  · intro h B
    have he : (B.image Subtype.val)⊆A := by
      intro a ha
      obtain ⟨b,_,rfl⟩ := mem_image.mp ha
      exact b.prop
    have H := h _ he
    rw [card_image_of_injective _ Subtype.val_injective] at H
    have hn : N U (B.image Subtype.val)=B.biUnion (fun a : A => U a.val) := by
      ext v
      simp only [mem_N,mem_biUnion,mem_image]
      constructor
      · rintro ⟨_,⟨a,ha,rfl⟩,h⟩
        exact ⟨a,ha,h⟩
      · rintro ⟨a,ha,h⟩
        exact ⟨a.val,⟨a,ha,rfl⟩,h⟩
    rwa [hn] at H
  · intro h B hB
    let f : B ↪ A := ⟨fun a => ⟨a.val,hB a.prop⟩,
      fun _ _ h => Subtype.ext (congrArg (fun a : A => a.val) h)⟩
    let C := B.attach.map f
    have he : C.card=B.card := by simp [C]
    have H := h C
    rw [he] at H
    apply H.trans (card_le_card _)
    intro a ha
    obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp ha
    obtain ⟨b,_,rfl⟩ := mem_map.mp hj
    exact mem_N.mpr ⟨b.val,b.prop,hj'⟩

theorem tight_union {U : α → Finset β} {I A B : Finset α} (hI : Indep U I)
    (ha : A⊆I) (hb : B⊆I) (hA : (N U A).card=A.card) (hB : (N U B).card=B.card) :
    (N U (A∪B)).card=(A∪B).card := by
  have lower := hI _ (union_subset ha hb)
  have hI' : N U (A∩B)⊆N U A∩N U B := subset_inter
    (mono_N inter_subset_left) (mono_N inter_subset_right)
  have h := (hI _ (inter_subset_left.trans ha)).trans (card_le_card hI')
  have e₁ := card_union_add_card_inter A B
  have e₂ := card_union_add_card_inter (N U A) (N U B)
  rw [← union_N,hA,hB] at e₂
  omega

theorem blocked {U : α → Finset β} {I : Finset α} (hI : Indep U I)
    (a : α) (ha : a∉I) (hn : ¬Indep U (insert a I)) :
    ∃ T ⊆ I, (N U T).card=T.card ∧ U a⊆N U T := by
  classical
  unfold Indep at hn
  push Not at hn
  obtain ⟨B,hB,hC⟩ := hn
  have has : a∈B := by
    by_contra h
    have H : B⊆I := fun x hx => (mem_insert.mp (hB hx)).resolve_left (fun he => h (he ▸ hx))
    exact (not_lt_of_ge (hI B H)) hC
  let T := B.erase a
  have hT : T⊆I := by
    intro j hj
    obtain ⟨hne,hm⟩ := mem_erase.mp hj
    exact (mem_insert.mp (hB hm)).resolve_left hne
  have hE : insert a T=B := insert_erase has
  have hb : B.card=T.card+1 := by
    rw [← hE,card_insert_of_notMem (notMem_erase _ _)]
  have hOne : T.card≤(N U T).card := hI T hT
  have hTwo : (N U T).card≤(N U B).card := card_le_card (mono_N (erase_subset a B))
  have hL : (N U B).card≤T.card := by omega
  have he : N U T=N U B := eq_of_subset_of_card_le (mono_N (erase_subset a B)) (hL.trans hOne)
  refine ⟨T,hT,by omega,?_⟩
  rw [he,← hE,insert_N]
  exact subset_union_left

theorem exchange {U : α → Finset β} {I J : Finset α} (hI : Indep U I) (hJ : Indep U J)
    (h : I.card<J.card) : ∃ a∈J \ I, Indep U (insert a I) := by
  classical
  by_contra he
  have hb (a : α) (ha : a∈J\I) : ¬Indep U (insert a I) := fun hn => he ⟨a,ha,hn⟩
  have HH (K : Finset α) (hK : K⊆J\I) :
      ∃ T⊆I, (N U T).card=T.card ∧ N U K⊆N U T := by
    induction K using Finset.induction_on with
    | empty => exact ⟨∅,empty_subset _,by simp [N],by simp [N]⟩
    | insert a K ha ih =>
      obtain ⟨T,hT,hTi,hN⟩ := ih (fun a ha => hK (mem_insert_of_mem ha))
      have ha' := hK (mem_insert_self a K)
      obtain ⟨V,hV,hVi,hU⟩ := blocked hI a (mem_sdiff.mp ha').2 (hb a ha')
      refine ⟨V∪T,union_subset hV hT,tight_union hI hV hT hVi hTi,?_⟩
      rw [insert_N,union_N]
      exact union_subset_union hU hN
  obtain ⟨T,hT,hR,hC⟩ := HH (J\I) Subset.rfl
  let K := (J\I)∪(J∩T)
  have hK : K⊆J := union_subset sdiff_subset inter_subset_left
  have hN : N U K⊆N U T := by
    unfold K
    rw [union_N]
    exact union_subset hC (mono_N inter_subset_right)
  have hS := (hJ K hK).trans ((card_le_card hN).trans_eq hR)
  have d : Disjoint (J\I) (J∩T) := by
    apply disjoint_left.mpr
    exact fun a ha hb => (mem_sdiff.mp ha).2 (hT (mem_inter.mp hb).2)
  have hB : (J\I).card+(J∩T).card≤T.card := by
    simpa only [K,card_union_of_disjoint d] using hS
  have c₁ := card_sdiff_add_card_inter J I
  have c₂ := card_sdiff_add_card_inter T J
  have hTU : T\J⊆I\J := fun _ ha => mem_sdiff.mpr ⟨hT (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩
  have c₃ := card_le_card hTU
  have c₄ := card_sdiff_add_card_inter I J
  rw [inter_comm T J] at c₂
  rw [inter_comm I J] at c₄
  omega

theorem extend_max {U : α → Finset β} {A I : Finset α} (hi : I⊆A) (hI : Indep U I) :
    ∃ J, I⊆J ∧ Maximal U A J := by
  classical
  let F : Finset (Finset α) := univ.filter (fun J => I⊆J ∧ J⊆A ∧ Indep U J)
  have he : F.Nonempty := ⟨I,mem_filter.mpr ⟨mem_univ _,Subset.rfl,hi,hI⟩⟩
  obtain ⟨J,hJ,hMax⟩ := exists_max_image F Finset.card he
  have ⟨hIJ,hJA,hJ'⟩ := (mem_filter.mp hJ).2
  refine ⟨J,hIJ,hJA,hJ',?_⟩
  intro K hKA hk
  by_contra h
  obtain ⟨a,ha,hA⟩ := exchange hJ' hk (lt_of_not_ge h)
  have H : insert a J∈F := mem_filter.mpr
    ⟨mem_univ _,fun i hi => mem_insert_of_mem (hIJ hi),insert_subset (hKA (mem_sdiff.mp ha).1) hJA,hA⟩
  have he := hMax _ H
  rw [card_insert_of_notMem (mem_sdiff.mp ha).2] at he
  omega

theorem nested_max {U : α → Finset β} (A : ℕ → Finset α) (hA : Monotone A) (k : ℕ) :
    ∃ I, Maximal U (A k) I ∧ ∀ j≤k, Maximal U (A j) (I∩A j) := by
  induction k with
  | zero =>
    have hb : Indep U (∅ : Finset α) := by intro B h; rw [subset_empty.mp h]; simp
    obtain ⟨I,_,hI⟩ := extend_max (empty_subset (A 0)) hb
    refine ⟨I,hI,?_⟩
    intro j hj
    have h : j=0 := by omega
    subst j
    rwa [inter_eq_left.mpr hI.1]
  | succ k ih =>
    obtain ⟨I,hI,h⟩ := ih
    obtain ⟨J,hIJ,hJ⟩ := extend_max (hI.1.trans (hA (Nat.le_succ k))) hI.2.1
    refine ⟨J,hJ,?_⟩
    intro j hj
    by_cases he : j=k+1
    · subst j
      rwa [inter_eq_left.mpr hJ.1]
    · have hj' : j≤k := by omega
      have H := h j hj'
      have hSub : I∩A j⊆J∩A j := inter_subset_inter hIJ (by rfl)
      have hL : J∩A j⊆A j := inter_subset_right
      have hD : Indep U (J∩A j) := down inter_subset_left hJ.2.1
      rw [← eq_of_subset_of_card_le hSub (H.2.2 _ hL hD)]
      exact H

theorem padded {U : α → Finset β} (A : Finset α) (d : ℕ)
    (h : ∀ B⊆A, B.card≤(N U B).card+d) :
    ∃ I⊆A, Indep U I ∧ A.card≤I.card+d := by
  classical
  let V (e : A) : Finset (β⊕Fin d) :=
    (U e.val).disjSum univ
  have H (B : Finset A) : B.card≤(B.biUnion V).card := by
    by_cases hB : B=∅
    · simp [hB]
    have hZ : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB
    have eq : B.biUnion V=(N U (B.image Subtype.val)).disjSum (univ : Finset (Fin d)) := by
      ext v
      cases v with
      | inl v => simp [V,mem_N,mem_biUnion,mem_image]
      | inr v =>
        obtain ⟨⟨a,ha⟩,hb⟩ := hZ
        simp [V,mem_biUnion]
        exact ⟨a,ha,hb⟩
    have hsub : B.image Subtype.val⊆A := by
      intro a ha
      obtain ⟨b,_,rfl⟩ := mem_image.mp ha
      exact b.prop
    have H := h _ hsub
    simpa [eq,card_image_of_injective _ Subtype.val_injective] using H
  obtain ⟨f,hi,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' V).mp H
  let B : Finset A := univ.filter (fun e => ∃ v, f e=Sum.inl v)
  let I : Finset α := B.image Subtype.val
  have hI : I⊆A := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    exact b.prop
  have real (a : I) : ∃ v, f ⟨a.val,hI a.prop⟩=Sum.inl v ∧ v∈U a.val := by
    obtain ⟨b,hb,hq⟩ := mem_image.mp a.prop
    have he : (⟨a.val,hI a.prop⟩ : A)=b := Subtype.ext hq.symm
    obtain ⟨v,hv⟩ := (mem_filter.mp hb).2
    refine ⟨v,he.symm ▸ hv,?_⟩
    have H := hf b
    rw [hv] at H
    simpa [V,hq] using H
  choose g hg hg' using real
  have gm : Function.Injective g := by
    intro a b he
    apply Subtype.ext
    exact congrArg (fun a : A => a.val) (hi ((hg a).trans (he ▸ (hg b).symm)))
  let C : Finset A := univ\B
  have hb (e : C) : ∃ b : Fin d, f e.val=Sum.inr b := by
    have H := (mem_sdiff.mp e.prop).2
    cases he : f e.val with
    | inl a => exact (H (mem_filter.mpr ⟨mem_univ _,a,he⟩)).elim
    | inr b => exact ⟨b,rfl⟩
  choose t ht using hb
  have tm : Function.Injective t := by
    intro a b he
    exact Subtype.ext (hi ((ht a).trans (he ▸ (ht b).symm)))
  have hBad := Fintype.card_le_of_injective t tm
  simp only [Fintype.card_coe,Fintype.card_fin] at hBad
  change ((univ : Finset A)\B).card≤d at hBad
  have hCard := card_sdiff_add_card_eq_card (subset_univ B)
  simp only [card_univ,Fintype.card_coe] at hCard
  refine ⟨I,hI,(indep_iff _ _).mpr ⟨g,gm,hg'⟩,?_⟩
  change A.card≤(B.image Subtype.val).card+d
  rw [card_image_of_injective _ Subtype.val_injective]
  omega

end matching

section components

abbrev V (n : ℕ) := Fin n
abbrev Edge (n : ℕ) := V n × V n

def Adj {n : ℕ} (A : Finset (Edge n)) (u v : V n) :=
  ∃ e∈A, (e.1=u ∧ e.2=v) ∨ (e.1=v ∧ e.2=u)
abbrev Reach {n : ℕ} (A : Finset (Edge n)) := Relation.ReflTransGen (Adj A)

theorem adj_sym {n : ℕ} {A : Finset (Edge n)} {u v : V n} (h : Adj A u v) : Adj A v u := by
  obtain ⟨e,he,hv⟩ := h
  exact ⟨e,he,hv.symm⟩

theorem reach_sym {n : ℕ} {A : Finset (Edge n)} {u v : V n} (h : Reach A u v) : Reach A v u := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact Relation.ReflTransGen.head (adj_sym e) ih

theorem edge_reach {n : ℕ} {A : Finset (Edge n)} {e : Edge n} (he : e∈A) :
    Reach A e.1 e.2 := Relation.ReflTransGen.single ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩

noncomputable def cell {n : ℕ} (A : Finset (Edge n)) (u : V n) : Finset (V n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (fun v => ∀ U : Finset (V n), u∈U → (∀ f∈A, f.1∈U ↔ f.2∈U) → v∈U)

noncomputable def cells {n : ℕ} (A : Finset (Edge n)) := (univ : Finset (V n)).image (cell A)

theorem mem_cell {n : ℕ} {A : Finset (Edge n)} {u v : V n} : v∈cell A u ↔ Reach A u v := by
  classical
  simp only [cell,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    let U : Finset (V n) := univ.filter (Reach A u)
    have HU (a : V n) : a∈U ↔ Reach A u a := by simp [U]
    have hU (e : Edge n) (he : e∈A) : e.1∈U ↔ e.2∈U := by
      rw [HU,HU]
      exact ⟨fun p => p.trans (edge_reach he),fun p => p.trans (reach_sym (edge_reach he))⟩
    exact (HU v).mp (h U ((HU u).mpr .refl) hU)
  · intro h U hu hU
    induction h with
    | refl => exact hu
    | tail _ e ih =>
      obtain ⟨a,ha,he|he⟩ := e
      · rw [← he.1] at ih
        rw [← he.2]
        exact (hU a ha).mp ih
      · rw [← he.2] at ih
        rw [← he.1]
        exact (hU a ha).mpr ih

theorem cell_eq {n : ℕ} {A : Finset (Edge n)} {u v : V n} (h : Reach A u v) :
    cell A u=cell A v := by
  ext x
  rw [mem_cell,mem_cell]
  exact ⟨fun p => (reach_sym h).trans p,fun p => h.trans p⟩

theorem cell_key {n : ℕ} {A : Finset (Edge n)} {U : Finset (V n)} (hU : U∈cells A) (v : V n) :
    cell A v=U ↔ v∈U := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hU
  constructor
  · intro h
    rw [← h]
    exact mem_cell.mpr .refl
  · intro h
    exact (cell_eq (mem_cell.mp h)).symm

theorem inside_link {n : ℕ} {A : Finset (Edge n)} {U : Finset (V n)} (hU : U∈cells A)
    {e : Edge n} (he : e∈A) : e.1∈U ↔ e.2∈U := by
  rw [← cell_key hU,← cell_key hU,cell_eq (edge_reach he)]

noncomputable def inside {n : ℕ} (A : Finset (Edge n)) (U : Finset (V n)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  A.filter (fun e => e.1∈U)

theorem mem_inside {n : ℕ} {A : Finset (Edge n)} {U : Finset (V n)} {e : Edge n} :
    e∈inside A U ↔ e∈A ∧ e.1∈U := by simp [inside]

def ends {n : ℕ} (e : Edge n) : Finset (V n) := {e.1,e.2}
def slots {n : ℕ} (S : Finset (V n)) (e : Edge n) : Finset (V n) := ends e \ S

theorem mem_ends {n : ℕ} {e : Edge n} {v : V n} : v∈ends e ↔ v=e.1 ∨ v=e.2 := by simp [ends]
theorem mem_slots {n : ℕ} {S : Finset (V n)} {e : Edge n} {v : V n} :
    v∈slots S e ↔ (v=e.1 ∨ v=e.2) ∧ v∉S := by simp only [slots,mem_sdiff,mem_ends]

theorem slots_diff {n : ℕ} (S : Finset (V n)) (B : Finset (Edge n)) :
    N (slots S) B=N ends B \ S := by
  ext v
  simp only [mem_sdiff,mem_N,mem_slots,mem_ends]
  aesop

noncomputable def D {n : ℕ} (A : Finset (Edge n)) (S : Finset (V n)) :=
  ∑ U∈cells A, ((inside A U).card+(S∩U).card-U.card)

theorem cell_edge_sum {n : ℕ} (A B : Finset (Edge n)) :
    B.card=∑ U∈cells A, (inside B U).card := by
  have H : (B : Set (Edge n)).MapsTo (fun e => cell A e.1) (cells A) := by
    intro e he
    exact mem_image.mpr ⟨e.1,mem_univ _,rfl⟩
  rw [card_eq_sum_card_fiberwise H]
  apply Finset.sum_congr rfl
  intro U hU
  congr 1
  ext e
  simp [mem_inside,cell_key hU]

theorem local_neighbors {n : ℕ} {A B : Finset (Edge n)} (hB : B⊆A) {U : Finset (V n)}
    (hU : U∈cells A) (S : Finset (V n)) :
    N (slots S) (inside B U)=(N (slots S) B).filter (fun v => v∈U) := by
  ext v
  simp only [mem_N,mem_filter,mem_inside,mem_slots]
  constructor
  · rintro ⟨e,⟨he,hu⟩,⟨h|h,hs⟩⟩
    · exact ⟨⟨e,he,Or.inl h,hs⟩,h ▸ hu⟩
    · exact ⟨⟨e,he,Or.inr h,hs⟩,h ▸ (inside_link hU (hB he)).mp hu⟩
  · rintro ⟨⟨e,he,⟨h|h,hs⟩⟩,hv⟩
    · exact ⟨e,⟨he,h ▸ hv⟩,Or.inl h,hs⟩
    · exact ⟨e,⟨he,(inside_link hU (hB he)).mpr (h ▸ hv)⟩,Or.inr h,hs⟩

theorem cell_neighbor_sum {n : ℕ} (A B : Finset (Edge n)) (hB : B⊆A) (S : Finset (V n)) :
    (N (slots S) B).card=∑ U∈cells A, (N (slots S) (inside B U)).card := by
  have H : (N (slots S) B : Set (V n)).MapsTo (cell A) (cells A) := by
    intro v hv
    exact mem_image.mpr ⟨v,mem_univ _,rfl⟩
  rw [card_eq_sum_card_fiberwise H]
  apply Finset.sum_congr rfl
  intro U hU
  rw [local_neighbors hB hU]
  congr 1
  ext v
  simp [cell_key hU]

theorem crossing {n : ℕ} {A : Finset (Edge n)} {u v : V n}
    (h : Reach A u v) (T : Finset (V n)) (hu : u∈T) (hv : v∉T) :
    ∃ e∈A, (e.1∈T ∧ e.2∉T) ∨ (e.2∈T ∧ e.1∉T) := by
  induction h with
  | refl => exact (hv hu).elim
  | @tail b c h₁ h₂ ih =>
    by_cases hb : b∈T
    · obtain ⟨e,he,H|H⟩ := h₂
      · exact ⟨e,he,Or.inl ⟨H.1 ▸ hb,H.2 ▸ hv⟩⟩
      · exact ⟨e,he,Or.inr ⟨H.2 ▸ hb,H.1 ▸ hv⟩⟩
    · exact ih hb

theorem edge_growth {n : ℕ} (A : Finset (Edge n)) (U : Finset (V n)) (hU : U∈cells A)
    (T : Finset (V n)) (hT : T⊆U) (ht : T.Nonempty) :
    (U\T).card≤((inside A U).filter (fun e => e.1∉T ∨ e.2∉T)).card := by
  classical
  have H (k : ℕ) : ∀ T : Finset (V n), T⊆U → T.Nonempty → (U\T).card=k →
      (U\T).card≤((inside A U).filter (fun e => e.1∉T ∨ e.2∉T)).card := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro T hT ht hK
      by_cases he : k=0
      · omega
      obtain ⟨v,hv⟩ := card_pos.mp (show 0<(U\T).card by omega)
      obtain ⟨u,hu⟩ := ht
      have hh : Reach A u v := by
        apply mem_cell.mp
        rw [(cell_key hU u).mpr (hT hu)]
        exact (mem_sdiff.mp hv).1
      obtain ⟨e,he,hc⟩ := crossing hh T hu (mem_sdiff.mp hv).2
      have pick : ∃ a∉T, a∈U ∧ e∈inside A U ∧
          (e.1∉T ∨ e.2∉T) ∧ e.1∈insert a T ∧ e.2∈insert a T := by
        rcases hc with h | h
        · have hL := hT h.1
          exact ⟨e.2,h.2,(inside_link hU he).mp hL,mem_inside.mpr ⟨he,hL⟩,Or.inr h.2,
            mem_insert_of_mem h.1,mem_insert_self _ _⟩
        · have hR := hT h.1
          have hL := (inside_link hU he).mpr hR
          exact ⟨e.1,h.2,hL,mem_inside.mpr ⟨he,hL⟩,Or.inl h.2,
            mem_insert_self _ _,mem_insert_of_mem h.1⟩
      obtain ⟨a,ha,hu,hE,hOut,h₁,h₂⟩ := pick
      let T' := insert a T
      have hT' : T'⊆U := insert_subset hu hT
      have hCount : (U\T').card+1=(U\T).card := by
        rw [card_sdiff_of_subset hT',card_sdiff_of_subset hT,show T'.card=T.card+1 from card_insert_of_notMem ha]
        have h := card_le_card hT'
        rw [show T'.card=T.card+1 from card_insert_of_notMem ha] at h
        omega
      have hb := ih (U\T').card (by omega) T' hT' ⟨a,mem_insert_self _ _⟩ rfl
      have hSub : (inside A U).filter (fun e => e.1∉T' ∨ e.2∉T') ⊂
          (inside A U).filter (fun e => e.1∉T ∨ e.2∉T) := by
        apply ssubset_iff_subset_ne.mpr
        constructor
        · intro e he
          obtain ⟨hE,hO⟩ := mem_filter.mp he
          exact mem_filter.mpr ⟨hE,hO.imp (fun h t => h (mem_insert_of_mem t))
            (fun h t => h (mem_insert_of_mem t))⟩
        · intro he
          have ho : e∈(inside A U).filter (fun e => e.1∉T ∨ e.2∉T) := mem_filter.mpr ⟨hE,hOut⟩
          rw [← he] at ho
          exact ((mem_filter.mp ho).2).elim (fun h => h h₁) (fun h => h h₂)
      have hLt := card_lt_card hSub
      omega
  exact H _ T hT ht rfl

theorem hall_deficit {n : ℕ} (A B : Finset (Edge n)) (hB : B⊆A) (S : Finset (V n)) :
    B.card≤(N (slots S) B).card+D A S := by
  classical
  rw [cell_edge_sum A B,cell_neighbor_sum A B hB S,D,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro U hU
  let I := inside B U
  let J := inside A U
  let T := N ends I
  have sub : I⊆J := fun e he => mem_inside.mpr ⟨hB (mem_inside.mp he).1,(mem_inside.mp he).2⟩
  have hT : T⊆U := by
    intro v hv
    obtain ⟨e,he,hv⟩ := mem_N.mp hv
    obtain ⟨hb,hu⟩ := mem_inside.mp he
    rcases mem_ends.mp hv with rfl | rfl
    · exact hu
    · exact (inside_link hU (hB hb)).mp hu
  have calcUS : (U\S).card=U.card-(S∩U).card := by rw [card_sdiff,inter_comm]
  by_cases he : I=∅
  · change I.card≤_
    simp [he]
  · have ht : T.Nonempty := by
      obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr he
      exact ⟨e.1,mem_N.mpr ⟨e,he,mem_ends.mpr (Or.inl rfl)⟩⟩
    have hGrowth := edge_growth A U hU T hT ht
    let K := J.filter (fun e => e.1∉T ∨ e.2∉T)
    have hD : Disjoint I K := by
      apply disjoint_left.mpr
      intro e he hk
      have h₁ : e.1∈T := mem_N.mpr ⟨e,he,mem_ends.mpr (Or.inl rfl)⟩
      have h₂ : e.2∈T := mem_N.mpr ⟨e,he,mem_ends.mpr (Or.inr rfl)⟩
      exact ((mem_filter.mp hk).2).elim (fun h => h h₁) (fun h => h h₂)
    have hu : I.card+K.card≤J.card := by
      rw [← card_union_of_disjoint hD]
      exact card_le_card (union_subset sub (filter_subset _ _))
    have hv : U\S⊆(T\S)∪(U\T) := by
      intro a ha
      obtain ⟨ha,hs⟩ := mem_sdiff.mp ha
      by_cases he : a∈T
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨he,hs⟩))
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨ha,he⟩))
    have hSlot : (U\S).card≤(T\S).card+(U\T).card := (card_le_card hv).trans (card_union_le _ _)
    change (U\T).card≤K.card at hGrowth
    change I.card≤(N (slots S) I).card+(J.card+(S∩U).card-U.card)
    rw [slots_diff,show N ends I=T from rfl]
    have hCard := card_le_card (inter_subset_right : S∩U⊆U)
    omega

theorem deficit_lower {n : ℕ} (A I : Finset (Edge n)) (S : Finset (V n))
    (hI : I⊆A) (h : Indep (slots S) I) :
    I.card+D A S≤A.card := by
  rw [cell_edge_sum A I,cell_edge_sum A A,D,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro U hU
  have ht : inside I U⊆I := by intro e he; exact (mem_inside.mp he).1
  have hB : inside I U⊆inside A U := fun e he =>
    mem_inside.mpr ⟨hI (mem_inside.mp he).1,(mem_inside.mp he).2⟩
  have hSub : N (slots S) (inside I U)⊆U\S := by
    intro v hv
    obtain ⟨e,he,hv⟩ := mem_N.mp hv
    obtain ⟨hE,hU'⟩ := mem_inside.mp he
    obtain ⟨hW,hS⟩ := mem_slots.mp hv
    apply mem_sdiff.mpr
    refine ⟨?_,hS⟩
    rcases hW with rfl | rfl
    · exact hU'
    · exact (inside_link hU (hI hE)).mp hU'
  have hC := (h _ ht).trans (card_le_card hSub)
  have hQ := card_le_card hB
  have hP := card_le_card (inter_subset_right : S∩U⊆U)
  rw [card_sdiff] at hC
  omega

theorem optimum_count {n : ℕ} (A I : Finset (Edge n)) (S : Finset (V n))
    (h : Maximal (slots S) A I) : A.card=I.card+D A S := by
  apply le_antisymm _ (deficit_lower A I S h.1 h.2.1)
  obtain ⟨J,hJ,hN,hC⟩ := padded A (D A S) (fun B he => hall_deficit A B he S)
  exact hC.trans (Nat.add_le_add_right (h.2.2 _ hJ hN) _)

end components

section covers

noncomputable def edges {n : ℕ} (G : SimpleGraph (V n)) : Finset (Edge n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (univ : Finset (Edge n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)

noncomputable def degree {n : ℕ} (G : SimpleGraph (V n)) (v : V n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (univ.filter (fun w => G.Adj v w)).card

noncomputable def leaves {n : ℕ} (G : SimpleGraph (V n)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (fun u : V n => degree G u=1)

noncomputable def pin {n : ℕ} (S : Finset (V n)) (v : V n) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if v∈S then 1 else 0

def Legal {n : ℕ} (G : SimpleGraph (V n)) (q : ℕ) (h : V n → ℕ) (x : V n → V n → ℕ) :=
  (∀ u v, G.Adj u v → x u v≤q ∧ q≤x u v+x v u) ∧
  (∀ u v z, G.Adj u v → G.Adj u z → v≠z → q≤x u v+x u z) ∧
  ∀ i∈leaves G, ∀ j, G.Adj i j → x i j=h i

def fee {n : ℕ} (E : Finset (Edge n)) (w : Edge n → ℕ) (x : V n → V n → ℕ) :=
  ∑ e∈E, w e*(x e.1 e.2+x e.2 e.1)

noncomputable def active {n : ℕ} (E : Finset (Edge n)) (w : Edge n → ℕ) (t : ℕ) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  E.filter (fun e => t < w e)

noncomputable def extra {n : ℕ} (E : Finset (Edge n)) (x : V n → V n → ℕ) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  E.filter (fun e => x e.1 e.2+x e.2 e.1=2)

theorem me {n : ℕ} {G : SimpleGraph (V n)} {e : Edge n} : e∈edges G ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by
  simp [edges]

theorem ml {n : ℕ} {G : SimpleGraph (V n)} {u : V n} : u∈leaves G ↔ degree G u=1 := by
  simp [leaves]

theorem ma {n : ℕ} {E : Finset (Edge n)} {w : Edge n → ℕ} {t : ℕ} {e : Edge n} :
    e∈active E w t ↔ e∈E ∧ t < w e := by simp [active]

theorem mx {n : ℕ} {E : Finset (Edge n)} {x : V n → V n → ℕ} {e : Edge n} :
    e∈extra E x ↔ e∈E ∧ x e.1 e.2+x e.2 e.1=2 := by simp [extra]

theorem leaf_one {n : ℕ} {G : SimpleGraph (V n)} {u v z : V n} (hu : u∈leaves G)
    (hv : G.Adj u v) (hz : G.Adj u z) : v=z := by
  classical
  have h := ml.mp hu
  unfold degree at h
  obtain ⟨j,hj⟩ := card_eq_one.mp h
  have H (k) (hk : G.Adj u k) : k=j := by
    have hi : k∈(univ.filter (fun w => G.Adj u w)) := mem_filter.mpr ⟨mem_univ _,hk⟩
    have hh : k∈({j} : Finset (V n)) := hj ▸ hi
    exact mem_singleton.mp hh
  exact (H v hv).trans (H z hz).symm

theorem no_two_leaves {n : ℕ} (hn : 3≤n) {G : SimpleGraph (V n)} (hG : G.Connected)
    {u v : V n} (ha : G.Adj u v) (hu : u∈leaves G) (hv : v∈leaves G) : False := by
  classical
  have h (a b : V n) (ha' : a=u ∨ a=v) (h : G.Adj a b) : b=u ∨ b=v := by
    rcases ha' with rfl | rfl
    · exact Or.inr (leaf_one hu h ha)
    · exact Or.inl (leaf_one hv h (G.adj_symm ha))
  have path {a b : V n} (p : G.Walk a b) (ha : a=u ∨ a=v) : b=u ∨ b=v := by
    induction p with
    | nil => exact ha
    | cons e _ ih => exact ih (h _ _ ha e)
  have all (a : V n) : a=u ∨ a=v := by
    obtain ⟨p⟩ := hG.preconnected u a
    exact path p (Or.inl rfl)
  have eq : ({u,v} : Finset (V n))=univ := by ext i; simp [all]
  have hC := congrArg Finset.card eq
  simp [G.ne_of_adj ha] at hC
  omega

def key {n : ℕ} (u v : V n) : Edge n := (min u v,max u v)

theorem key_sym {n : ℕ} (u v : V n) : key u v=key v u := by simp [key,min_comm,max_comm]

theorem key_eq {n : ℕ} {u v : V n} (h : u≤v) : key u v=(u,v) := by
  simp [key,min_eq_left h,max_eq_right h]

theorem key_mem {n : ℕ} {G : SimpleGraph (V n)} {u v : V n} (h : G.Adj u v) :
    key u v∈edges G := by
  rcases lt_or_gt_of_ne (G.ne_of_adj h) with hL | hR
  · rw [key_eq hL.le]
    exact me.mpr ⟨hL,h⟩
  · rw [key_sym,key_eq hR.le]
    exact me.mpr ⟨hR,G.adj_symm h⟩

theorem leaf_edge_unique {n : ℕ} {G : SimpleGraph (V n)} {u : V n} (hu : u∈leaves G)
    {e f : Edge n} (he : e∈edges G) (hf : f∈edges G) (hU : u∈ends e) (hV : u∈ends f) : e=f := by
  rcases mem_ends.mp hU with h₁ | h₁ <;> rcases mem_ends.mp hV with h₂ | h₂
  · have H : e.1=f.1 := h₁.symm.trans h₂
    have he' : G.Adj u e.2 := by rw [h₁]; exact (me.mp he).2
    have hf' : G.Adj u f.2 := by rw [h₂]; exact (me.mp hf).2
    exact Prod.ext H (leaf_one hu he' hf')
  · have he' : G.Adj u e.2 := by rw [h₁]; exact (me.mp he).2
    have hf' : G.Adj u f.1 := by rw [h₂]; exact G.adj_symm (me.mp hf).2
    have H := leaf_one hu he' hf'
    have U := (me.mp he).1
    have V := (me.mp hf).1
    rw [← h₁,H,h₂] at U
    exact (lt_asymm U V).elim
  · have he' : G.Adj u e.1 := by rw [h₁]; exact G.adj_symm (me.mp he).2
    have hf' : G.Adj u f.2 := by rw [h₂]; exact (me.mp hf).2
    have H := leaf_one hu he' hf'
    have U := (me.mp he).1
    have V := (me.mp hf).1
    rw [← h₁,H,h₂] at U
    exact (lt_asymm U V).elim
  · have H : e.2=f.2 := h₁.symm.trans h₂
    have he' : G.Adj u e.1 := by rw [h₁]; exact G.adj_symm (me.mp he).2
    have hf' : G.Adj u f.1 := by rw [h₂]; exact G.adj_symm (me.mp hf).2
    exact Prod.ext (leaf_one hu he' hf') H

theorem key_hit {n : ℕ} {u v : V n} : u∈ends (key u v) ∧ v∈ends (key u v) := by
  rcases le_total u v with h | h
  · rw [key_eq h]
    simp [mem_ends]
  · rw [key_sym,key_eq h]
    simp [mem_ends]

theorem edge_of_key {n : ℕ} {u v z : V n} (h : key u v=key u z) : v=z := by
  have h₁ := congrArg (fun e : Edge n => e.1.val+e.2.val) h
  have hh (u v : V n) : (key u v).1.val+(key u v).2.val=u.val+v.val := by
    rcases le_total u v with he | he
    · rw [key_eq he]
    · rw [key_sym,key_eq he,Nat.add_comm]
  rw [hh,hh] at h₁
  exact Fin.ext (by omega)

theorem non_double_match {n : ℕ} (G : SimpleGraph (V n)) (S : Finset (V n)) (hS : S⊆leaves G)
    (x : V n → V n → ℕ) (hx : Legal G 1 (pin S) x) :
    Indep (slots S) (edges G \ extra (edges G) x) := by
  classical
  let I := edges G \ extra (edges G) x
  let f (e : I) := if x e.val.1 e.val.2=0 then e.val.1 else e.val.2
  have props (e : I) : (f e=e.val.1 ∧ x e.val.1 e.val.2=0) ∨
      (f e=e.val.2 ∧ x e.val.2 e.val.1=0) := by
    have he := mem_sdiff.mp e.prop
    have hA := (me.mp he.1).2
    have h₁ := hx.1 _ _ hA
    have h₂ := (hx.1 _ _ (G.adj_symm hA)).1
    have he' : x e.val.1 e.val.2+x e.val.2 e.val.1≠2 :=
      fun h => he.2 (mx.mpr ⟨he.1,h⟩)
    by_cases h : x e.val.1 e.val.2=0
    · exact Or.inl ⟨if_pos h,h⟩
    · exact Or.inr ⟨if_neg h,by omega⟩
  have edge (e : I) : ∃ v, G.Adj (f e) v ∧ key (f e) v=e.val ∧ x (f e) v=0 := by
    obtain ⟨hf,h⟩ | ⟨hf,h⟩ := props e
    · have he := me.mp (mem_sdiff.mp e.prop).1
      exact ⟨e.val.2,hf.symm ▸ he.2, by rw [hf,key_eq he.1.le],hf.symm ▸ h⟩
    · have he := me.mp (mem_sdiff.mp e.prop).1
      exact ⟨e.val.1,hf.symm ▸ G.adj_symm he.2,by rw [hf,key_sym,key_eq he.1.le],hf.symm ▸ h⟩
  apply (indep_iff _ _).mpr
  refine ⟨f,?_,?_⟩
  · intro e e' h
    obtain ⟨u,ha,he,hz⟩ := edge e
    obtain ⟨v,hb,he',hz'⟩ := edge e'
    have HB : G.Adj (f e) v := h.symm ▸ hb
    have HZ : x (f e) v=0 := h.symm ▸ hz'
    have huv : u=v := by
      by_contra hh
      have hh := hx.2.1 _ _ _ ha HB hh
      omega
    apply Subtype.ext
    exact he.symm.trans (by rw [h,huv]; exact he')
  · intro e
    refine mem_slots.mpr ⟨(props e).imp And.left And.left,?_⟩
    intro h
    obtain ⟨v,ha,_,hz⟩ := edge e
    have hh := hx.2.2 _ (hS h) _ ha
    have hp : pin S (f e)=1 := by simp [pin,h]
    omega

noncomputable def forced {n : ℕ} (G : SimpleGraph (V n)) (S : Finset (V n)) (u : V n) :=
  u∈leaves G ∧ u∉S

theorem forced_member {n : ℕ} (G : SimpleGraph (V n)) (S : Finset (V n))
    {I : Finset (Edge n)} (hI : Maximal (slots S) (edges G) I)
    (f : I → V n) (hi : Function.Injective f) (hf : ∀ e, f e∈slots S e.val)
    {e : Edge n} (he : e∈edges G) {u : V n} (hu : forced G S u) (hU : u∈ends e) : e∈I := by
  classical
  by_contra hn
  let J : Finset (Edge n) := insert e I
  let F (a : J) : V n := if h : a.val=e then u else f ⟨a.val,
    (mem_insert.mp a.prop).resolve_left h⟩
  have old_not (a : I) : f a≠u := by
    intro eq
    have H : u∈ends a.val := eq ▸ (mem_sdiff.mp (hf a)).1
    exact hn ((leaf_edge_unique hu.1 (hI.1 a.prop) he H hU) ▸ a.prop)
  have hF : Function.Injective F := by
    intro a b h
    apply Subtype.ext
    by_cases ha : a.val=e <;> by_cases hb : b.val=e
    · exact ha.trans hb.symm
    · simp only [F,dite_eq_left ha,dite_eq_right hb] at h
      exact (old_not _ h.symm).elim
    · simp only [F,dite_eq_right ha,dite_eq_left hb] at h
      exact (old_not _ h).elim
    · simp only [F,dite_eq_right ha,dite_eq_right hb] at h
      exact congrArg (fun a : I => a.val) (hi h)
  have hU' (a : J) : F a∈slots S a.val := by
    by_cases h : a.val=e
    · have hm : u∈slots S e := mem_sdiff.mpr ⟨hU,hu.2⟩
      rw [show F a=u from dite_eq_left h,h]
      exact hm
    · simpa only [F,dite_eq_right h] using hf ⟨a.val,(mem_insert.mp a.prop).resolve_left h⟩
  have H : J.card≤I.card := hI.2.2 J (insert_subset he hI.1) ((indep_iff _ _).mpr ⟨F,hF,hU'⟩)
  change (insert e I).card≤I.card at H
  rw [card_insert_of_notMem hn] at H
  omega

theorem from_match {n : ℕ} (hn : 3≤n) (G : SimpleGraph (V n)) (hG : G.Connected)
    (S : Finset (V n)) (hS : S⊆leaves G) (I : Finset (Edge n)) (hI : Maximal (slots S) (edges G) I) :
    ∃ x, Legal G 1 (pin S) x ∧ extra (edges G) x=edges G\I := by
  classical
  obtain ⟨f,hi,hf⟩ := (indep_iff _ _).mp hI.2.1
  let g (a : I) := if forced G S a.val.1 then a.val.1 else if forced G S a.val.2 then a.val.2 else f a
  have choose_case (a : I) : g a=f a ∨ forced G S (g a) ∧ g a∈ends a.val := by
    by_cases h₁ : forced G S a.val.1 <;> by_cases h₂ : forced G S a.val.2 <;>
      simp [g,h₁,h₂,mem_ends]
  have hslots (a : I) : g a∈slots S a.val := by
    rcases choose_case a with h | ⟨h,he⟩
    · rw [h]
      exact hf a
    · exact mem_sdiff.mpr ⟨he,h.2⟩
  have ginj : Function.Injective g := by
    intro a b h
    have from_leaf (hv : (g a)∈leaves G) : a=b := Subtype.ext
      (leaf_edge_unique hv (hI.1 a.prop) (hI.1 b.prop) (mem_sdiff.mp (hslots a)).1
        (h.symm ▸ (mem_sdiff.mp (hslots b)).1))
    rcases choose_case a with ha | ⟨ha,_⟩
    · rcases choose_case b with hb | ⟨hb,_⟩
      · exact hi (ha.symm.trans (h.trans hb))
      · exact from_leaf (h.symm ▸ hb.1)
    · exact from_leaf ha.1
  have forced_hit (u v : V n) (he : G.Adj u v) (hU : forced G S u) :
      ∃ a : I, a.val=key u v ∧ g a=u := by
    have hm := forced_member G S hI f hi hf (key_mem he) hU (key_hit (u:=u) (v:=v)).1
    refine ⟨⟨key u v,hm⟩,rfl,?_⟩
    rcases lt_or_gt_of_ne (G.ne_of_adj he) with hL | hR
    · simp [g,key_eq hL.le,hU]
    · have hf : ¬forced G S v := fun hv => no_two_leaves hn hG he hU.1 hv.1
      simp [g,key_sym u v,key_eq hR.le,hf,hU]
  let x (u v : V n) : ℕ := if ∃ a : I, a.val=key u v ∧ g a=u then 0 else 1
  have xzero (u v : V n) : x u v=0 ↔ ∃ a : I, a.val=key u v ∧ g a=u := by
    by_cases h : ∃ a : I, a.val=key u v ∧ g a=u
    · rw [show x u v=0 from if_pos h]
      exact ⟨fun _ => h,fun _ => rfl⟩
    · rw [show x u v=1 from if_neg h]
      exact ⟨fun e => (by decide : (1 : ℕ)≠0) e |>.elim,fun p => (h p).elim⟩
  have xb (u v : V n) : x u v≤1 := by dsimp [x]; split <;> omega
  have oneZero (u v : V n) (hn : u≠v) :
      ¬(x u v=0 ∧ x v u=0) := by
    rintro ⟨h₁,h₂⟩
    obtain ⟨a,ha,ha'⟩ := (xzero _ _).mp h₁
    obtain ⟨b,hb,hb'⟩ := (xzero _ _).mp h₂
    have hc : a=b := Subtype.ext (ha.trans ((key_sym u v).trans hb.symm))
    exact hn (ha'.symm.trans (congrArg g hc |>.trans hb'))
  have hLegal : Legal G 1 (pin S) x := by
    refine ⟨?_,?_,?_⟩
    · intro u v h
      refine ⟨xb _ _,?_⟩
      have H := oneZero u v (G.ne_of_adj h)
      omega
    · intro u v z hV hZ hne
      by_contra he
      have h₁ : x u v=0 := by omega
      have h₂ : x u z=0 := by omega
      obtain ⟨a,ha,hA⟩ := (xzero _ _).mp h₁
      obtain ⟨b,hb,hB⟩ := (xzero _ _).mp h₂
      have he := ginj (hA.trans hB.symm)
      exact hne (edge_of_key (ha.symm.trans ((congrArg Subtype.val he).trans hb)))
    · intro u hu v hv
      by_cases h : u∈S
      · have hP : pin S u=1 := by simp [pin,h]
        have hx : ¬x u v=0 := by
          intro e
          obtain ⟨a,_,he⟩ := (xzero _ _).mp e
          exact (mem_sdiff.mp (hslots a)).2 (he.symm ▸ h)
        have := xb u v
        omega
      · have hP : pin S u=0 := by simp [pin,h]
        exact ((xzero _ _).mpr (forced_hit u v hv ⟨hu,h⟩)).trans hP.symm
  refine ⟨x,hLegal,?_⟩
  ext e
  rw [mx,mem_sdiff]
  constructor
  · rintro ⟨he,hF⟩
    refine ⟨he,fun hm => ?_⟩
    let a : I := ⟨e,hm⟩
    have hkey : key e.1 e.2=e := key_eq (me.mp he).1.le
    rcases (mem_slots.mp (hslots a)).1 with h | h
    · have hZ : x e.1 e.2=0 := (xzero e.1 e.2).mpr ⟨a,hkey.symm,h⟩
      have hB := xb e.2 e.1
      omega
    · have hZ : x e.2 e.1=0 := (xzero e.2 e.1).mpr ⟨a,by rw [key_sym,hkey],h⟩
      have hB := xb e.1 e.2
      omega
  · rintro ⟨he,hm⟩
    have hkey : key e.1 e.2=e := key_eq (me.mp he).1.le
    have hN₁ : x e.1 e.2≠0 := by
      intro h
      obtain ⟨a,ha,_⟩ := (xzero _ _).mp h
      exact hm ((ha.trans hkey) ▸ a.prop)
    have hN₂ : x e.2 e.1≠0 := by
      intro h
      obtain ⟨a,ha,_⟩ := (xzero _ _).mp h
      exact hm ((ha.trans ((key_sym _ _).trans hkey)) ▸ a.prop)
    exact ⟨he,by have := xb e.1 e.2; have := xb e.2 e.1; omega⟩

end covers

theorem level_weight {n : ℕ} (E F : Finset (Edge n)) (hF : F⊆E) (w : Edge n → ℕ) :
    (∑ e∈F, w e)=∑ t∈range (E.sup w), (active E w t∩F).card := by
  classical
  have he (e : Edge n) (he : e∈F) : w e=∑ t∈range (E.sup w), if t < w e then (1 : ℕ) else 0 := by
    have eq : (range (E.sup w)).filter (fun t => t < w e)=range (w e) := by
      ext t
      simp only [mem_filter,mem_range]
      have h := le_sup (f:=w) (hF he)
      exact ⟨And.right,fun ht => ⟨ht.trans_le h,ht⟩⟩
    rw [← Finset.sum_filter,eq]
    simp
  calc
    _ = ∑ e∈F, ∑ t∈range (E.sup w), if t < w e then (1 : ℕ) else 0 := Finset.sum_congr rfl he
    _ = ∑ t∈range (E.sup w), ∑ e∈F, if t < w e then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.sum_filter]
      have he : F.filter (fun e => t < w e)=active E w t∩F := by
        ext e
        rw [mem_filter,mem_inter,ma]
        exact ⟨fun ⟨h,h'⟩ => ⟨⟨hF h,h'⟩,h⟩,fun ⟨h,h'⟩ => ⟨h',h.2⟩⟩
      rw [he]
      simp

theorem fee_parts {n : ℕ} {G : SimpleGraph (V n)} {S : Finset (V n)}
    (x : V n → V n → ℕ) (h : Legal G 1 (pin S) x) (w : Edge n → ℕ) :
    fee (edges G) w x=(∑ e∈edges G, w e)+
      ∑ t∈range ((edges G).sup w), (extra (active (edges G) w t) x).card := by
  classical
  let E := edges G
  let F := extra E x
  have he (e : Edge n) (he : e∈E) :
      w e*(x e.1 e.2+x e.2 e.1)=w e+(if e∈F then w e else 0) := by
    have hA := (me.mp he).2
    have H₁ := h.1 _ _ hA
    have H₂ := (h.1 _ _ (G.adj_symm hA)).1
    by_cases hh : e∈F
    · rw [(mx.mp hh).2,ite_eq_left hh]
      ring
    · have eS : x e.1 e.2+x e.2 e.1=1 := by
        have hN : x e.1 e.2+x e.2 e.1≠2 := fun h => hh (mx.mpr ⟨he,h⟩)
        omega
      rw [eS,ite_eq_right hh,mul_one,add_zero]
  have hFE : F⊆E := fun _ he => (mx.mp he).1
  have hEq (t : ℕ) : active E w t∩F=extra (active E w t) x := by
    ext e
    rw [mem_inter,mx,mx]
    exact ⟨fun he => ⟨he.1,he.2.2⟩,fun he => ⟨he.1,(ma.mp he.1).1,he.2⟩⟩
  change ∑ e∈E, w e*(x e.1 e.2+x e.2 e.1)=_
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib]
  have hEF : E.filter (fun e => e∈F)=F := by
    ext e
    exact mem_filter.trans ⟨And.right,fun he => ⟨hFE he,he⟩⟩
  rw [← Finset.sum_filter,hEF,level_weight E F hFE w]
  simp only [hEq]
  rfl

theorem active_excess {n : ℕ} {G : SimpleGraph (V n)} (S : Finset (V n))
    (hS : S⊆leaves G) (x : V n → V n → ℕ) (h : Legal G 1 (pin S) x)
    (w : Edge n → ℕ) (t : ℕ) :
    D (active (edges G) w t) S≤(extra (active (edges G) w t) x).card := by
  let A := active (edges G) w t
  let B := extra A x
  let I := A\B
  have hBA : B⊆A := fun _ he => (mx.mp he).1
  have hI : I⊆edges G\extra (edges G) x := by
    intro e he
    obtain ⟨hE,hI⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨(ma.mp hE).1,fun h => hI (mx.mpr ⟨hE,(mx.mp h).2⟩)⟩
  have hD := deficit_lower A I S sdiff_subset (down hI (non_double_match G S hS x h))
  have hC : I.card+B.card=A.card := card_sdiff_add_card_eq_card hBA
  change D A S≤B.card
  omega

theorem build_all {n : ℕ} (hn : 3≤n) (G : SimpleGraph (V n)) (hG : G.Connected)
    (S : Finset (V n)) (hS : S⊆leaves G) (w : Edge n → ℕ) (hw : ∀ e∈edges G, 0 < w e) :
    ∃ x, Legal G 1 (pin S) x ∧ ∀ t∈range ((edges G).sup w),
      (extra (active (edges G) w t) x).card=D (active (edges G) w t) S := by
  let E := edges G
  let K := E.sup w
  let A (i : ℕ) := active E w (K-i)
  have hm : Monotone A := by
    intro a b h e he
    obtain ⟨hE,ht⟩ := ma.mp he
    exact ma.mpr ⟨hE,lt_of_le_of_lt (Nat.sub_le_sub_left h K) ht⟩
  have hAK : A K=E := by
    ext e
    simp only [A,Nat.sub_self,ma]
    exact ⟨And.left,fun h => ⟨h,hw _ h⟩⟩
  obtain ⟨I,hI,hS'⟩ := nested_max (U:=slots S) A hm K
  rw [hAK] at hI
  obtain ⟨x,hx,hX⟩ := from_match hn G hG S hS I hI
  refine ⟨x,hx,?_⟩
  intro t ht
  have hTK : t≤K := (mem_range.mp ht).le
  have eq : A (K-t)=active E w t := by
    dsimp only [A]
    rw [Nat.sub_sub_self hTK]
  have hOpt := hS' (K-t) (Nat.sub_le _ _)
  rw [eq] at hOpt
  let B := active E w t
  have H := optimum_count B (I∩B) S hOpt
  have hcard := card_sdiff_add_card_eq_card (inter_subset_right : I∩B⊆B)
  have he : extra B x=B\(I∩B) := by
    ext e
    rw [mx,mem_sdiff,mem_inter]
    have h (he : e∈B) : x e.1 e.2+x e.2 e.1=2 ↔ e∉I := by
      have he' : e∈E := (ma.mp he).1
      have h := (mx (E:=E) (x:=x) (e:=e)).symm
      rw [hX,mem_sdiff] at h
      exact ⟨fun h' => (h.mp ⟨he',h'⟩).2,fun h' => (h.mpr ⟨he',h'⟩).2⟩
    exact ⟨fun ⟨he,ht⟩ => ⟨he,fun hn => (h he).mp ht hn.1⟩,
      fun ⟨he,hn⟩ => ⟨he,(h he).mpr fun hi => hn ⟨hi,he⟩⟩⟩
  rw [show extra (active (edges G) w t) x=extra B x from rfl,he]
  change (B\(I∩B)).card=D B S
  change B.card=(I∩B).card+D B S at H
  omega

theorem main {n : ℕ} (hn : 3≤n) (G : SimpleGraph (V n)) (hG : G.Connected)
    (w : Edge n → ℕ) (hw : ∀ e∈edges G, 0 < w e) (S : Finset (V n)) (hS : S⊆leaves G) :
    let E := edges G
    let P := (∑ e∈E, w e)+∑ t∈range (E.sup w),D (active E w t) S
    (∃ x, Legal G 1 (pin S) x ∧ fee E w x=P) ∧
      ∀ x, Legal G 1 (pin S) x → P≤fee E w x ∧ (fee E w x=P ↔
        ∀ t∈range (E.sup w), (extra (active E w t) x).card=D (active E w t) S) := by
  intro E P
  have each (x) (hx : Legal G 1 (pin S) x) :
      fee E w x=P ↔ ∀ t∈range (E.sup w), (extra (active E w t) x).card=D (active E w t) S := by
    rw [show E=edges G from rfl,fee_parts x hx w]
    dsimp only [P]
    constructor
    · intro eq t ht
      have hL := active_excess S hS x hx w t
      apply le_antisymm _ hL
      by_contra he
      have h : D (active (edges G) w t) S < (extra (active (edges G) w t) x).card := by omega
      have hSum := Finset.sum_lt_sum
        (fun i (_ : i∈range ((edges G).sup w)) => active_excess S hS x hx w i) ⟨t,ht,h⟩
      change (∑ e∈edges G, w e)+ (∑ t∈range ((edges G).sup w), (extra (active (edges G) w t) x).card)=
        (∑ e∈edges G, w e)+∑ t∈range ((edges G).sup w), D (active (edges G) w t) S at eq
      omega
    · intro h
      rw [Finset.sum_congr rfl h]
  obtain ⟨x,hx,hxu⟩ := build_all hn G hG S hS w hw
  refine ⟨⟨x,hx,(each x hx).mpr hxu⟩,fun x hx => ⟨?_,each x hx⟩⟩
  rw [show E=edges G from rfl,fee_parts x hx w]
  exact Nat.add_le_add_left (Finset.sum_le_sum (fun t _ => active_excess S hS x hx w t)) _

end PEqualNP.Outside.L_lib_25662_aux

namespace PEqualNP.Outside.L_lib_25662_aux

open Finset
open scoped BigOperators

variable {n : Nat}

noncomputable def price (G : SimpleGraph (V n)) (w : Edge n → Nat) (q : Nat) (h : V n → Nat) :=
  sInf {p : Nat | ∃ x, Legal G q h x ∧ fee (edges G) w x=p}

lemma price_le {G : SimpleGraph (V n)} {w : Edge n → Nat} {q : Nat} {h : V n → Nat}
    {x : V n → V n → Nat} (hx : Legal G q h x) :
    price G w q h ≤ fee (edges G) w x := Nat.sInf_le ⟨x,hx,rfl⟩

lemma attained (hn : 3 ≤ n) (G : SimpleGraph (V n)) (hG : G.Connected)
    (w : Edge n → Nat) (q : Nat) (h : V n → Nat) (hh : ∀ i ∈ leaves G, h i≤q) :
    ∃ x, Legal G q h x ∧ fee (edges G) w x=price G w q h := by
  classical
  let f (u _ : V n) := if u∈leaves G then h u else q
  have hf : Legal G q h f := by
    refine ⟨?_,?_,?_⟩
    · intro u v huv
      by_cases hu : u∈leaves G
      · have hv : v∉leaves G := no_two_leaves hn hG huv hu
        simp [f,hu,hv,hh _ hu]
      · by_cases hv : v∈leaves G <;> simp [f,hu,hv]
    · intro u v z huv huz hvz
      have hu : u∉leaves G := fun hh => hvz (leaf_one hh huv huz)
      simp [f,hu]
    · intro u hu v huv
      simp [f,hu]
  have hNon : ({p : Nat | ∃ x, Legal G q h x ∧ fee (edges G) w x=p} : Set Nat).Nonempty :=
    ⟨_,f,hf,rfl⟩
  exact Nat.sInf_mem hNon

lemma min_fee {G : SimpleGraph (V n)} {w : Edge n → Nat} {q : Nat} {h : V n → Nat}
    {p : Nat} (hex : ∃ x, Legal G q h x ∧ fee (edges G) w x=p)
    (hl : ∀ x, Legal G q h x → p≤fee (edges G) w x) : price G w q h=p := by
  obtain ⟨x,hx,rfl⟩ := hex
  apply le_antisymm (price_le hx)
  obtain ⟨y,hy,he⟩ := Nat.sInf_mem (s := {p : Nat | ∃ x, Legal G q h x ∧ fee (edges G) w x=p}) ⟨_,x,hx,rfl⟩
  unfold price
  rw [← he]
  exact hl _ hy

def layer (q t x : Nat) := (if t<x then 1 else 0) + (if q≤t+x then 1 else 0)

def middle (q x : Nat) := if q/2 < x then 1 else 0

lemma layer_pair (q t x y : Nat) (ht : t<q/2) (h : q≤x+y) :
    2 ≤ layer q t x + layer q t y := by
  unfold layer
  split <;> split <;> split <;> split <;> omega

lemma middle_pair (q x y : Nat) (hodd : q%2=1) (h : q≤x+y) :
    1 ≤ middle q x + middle q y := by
  unfold middle
  split <;> split <;> omega

lemma count_below (a b : Nat) :
    ((range a).filter (fun t => t<b)).card=min a b := by
  have he : (range a).filter (fun t => t<b)=range (min a b) := by ext t; simp [lt_min_iff]
  rw [he,card_range]

lemma sum_layer (q x : Nat) (hx : x≤q) :
    (∑ t∈range (q/2),layer q t x)+(q%2)*middle q x=x := by
  unfold layer middle
  rw [sum_add_distrib,← card_filter,← card_filter,count_below]
  have he : (range (q/2)).filter (fun t => q≤t+x) =
      (range (q/2)).filter (fun t => ¬t<q-x) := by
    ext t
    simp only [mem_filter]
    exact and_congr_right (fun _ => by omega)
  rw [he]
  have hs := card_filter_add_card_filter_not (s := range (q/2)) (p := fun t => t<q-x)
  rw [count_below,card_range] at hs
  by_cases hodd : q%2=0
  · simp only [hodd,mul_zero,add_zero]
    omega
  · have h := show q%2=1 by omega
    rw [h,one_mul]
    split <;> omega

lemma fee_combo (E : Finset (Edge n)) (w : Edge n → ℕ) (T : Finset ℕ)
    (y : ℕ → V n → V n → ℕ) (z : V n → V n → ℕ) (c : ℕ) :
    fee E w (fun u v => (∑ t∈T,y t u v)+c*z u v) =
      (∑ t∈T,fee E w (y t))+c*fee E w z := by
  unfold fee
  rw [sum_comm,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  dsimp only
  rw [← Finset.mul_sum,sum_add_distrib]
  ring

lemma fee_decompose (G : SimpleGraph (V n)) (w : Edge n → Nat) (q : Nat)
    (x : V n → V n → Nat) (hx : ∀ u v, G.Adj u v → x u v≤q) :
    fee (edges G) w x =
      (∑ t∈range (q/2), fee (edges G) w (fun u v => layer q t (x u v)))+
        (q%2)*fee (edges G) w (fun u v => middle q (x u v)) := by
  rw [← fee_combo]
  unfold fee
  apply sum_congr rfl
  intro e he
  have huv := (me.mp he).2
  dsimp only
  rw [sum_layer _ _ (hx _ _ huv),sum_layer _ _ (hx _ _ huv.symm)]

lemma decomposition (hn : 3 ≤ n) (G : SimpleGraph (V n)) (hG : G.Connected)
    (w : Edge n → Nat) (q : Nat) (h : V n → Nat) (hh : ∀ i ∈ leaves G, h i≤q) :
    price G w q h = (∑ t∈range (q/2),price G w 2 (fun i => layer q t (h i)))+
      (q%2)*price G w 1 (fun i => middle q (h i)) := by
  classical
  let F (t : Nat) := price G w 2 (fun i => layer q t (h i))
  let B := price G w 1 (fun i => middle q (h i))
  obtain ⟨x,hx,hMin⟩ := attained hn G hG w q h hh
  apply le_antisymm
  · have hs (t : Nat) : ∃ y, Legal G 2 (fun i => layer q t (h i)) y ∧ fee (edges G) w y=F t :=
      attained hn G hG w _ _ (by intro i hi; unfold layer; split <;> split <;> omega)
    choose y hy hp using hs
    obtain ⟨z,hz,hz'⟩ := attained hn G hG w 1 (fun i => middle q (h i))
      (by intro i hi; unfold middle; split <;> omega)
    let f (u v : V n) := (∑ t∈range (q/2),y t u v)+(q%2)*z u v
    have hs₀ : (∑ _t∈range (q/2),2)=2*(q/2) := by simp [mul_comm]
    have fa : Legal G q h f := by
      have combine (u v a b : V n) (hs : ∀ t, 2≤y t u v+y t a b) (hs' : 1≤z u v+z a b) :
          q≤f u v+f a b := by
        have hs := sum_le_sum (s := range (q/2)) (fun t _ => hs t)
        rw [sum_add_distrib,hs₀] at hs
        have hw := Nat.mul_le_mul_left (q%2) hs'
        rw [mul_one,Nat.mul_add] at hw
        dsimp [f]
        omega
      refine ⟨fun u v huv => ⟨?_,combine u v v u (fun t => ((hy t).1 _ _ huv).2) (hz.1 _ _ huv).2⟩,
        fun u v a huv hua hne => combine u v u a (fun t => (hy t).2.1 _ _ _ huv hua hne)
          (hz.2.1 _ _ _ huv hua hne),?_⟩
      · have hs := sum_le_sum (s := range (q/2)) (fun t _ => ((hy t).1 _ _ huv).1)
        rw [hs₀] at hs
        have hw := Nat.mul_le_mul_left (q%2) (hz.1 _ _ huv).1
        rw [mul_one] at hw
        dsimp [f]
        omega
      · intro i hi j hj
        change (∑ t∈range (q/2),y t i j)+(q%2)*z i j=_
        rw [hz.2.2 i hi j hj, sum_congr rfl (fun t _ => (hy t).2.2 i hi j hj)]
        exact sum_layer _ _ (hh i hi)
    refine (price_le fa).trans_eq ?_
    change fee (edges G) w (fun u v => (∑ t∈range (q/2),y t u v)+(q%2)*z u v) = _
    rw [fee_combo,hz']
    have he := sum_congr (s₁ := range (q/2)) rfl (fun t _ => hp t)
    rw [he]
  · rw [← hMin,fee_decompose G w q x (fun u v huv => (hx.1 _ _ huv).1)]
    apply Nat.add_le_add
    · apply sum_le_sum
      intro t ht
      have ht := mem_range.1 ht
      apply price_le
      refine ⟨fun u v huv => ⟨?_,layer_pair q t _ _ ht (hx.1 _ _ huv).2⟩,
        fun u v z huv huz hn => layer_pair q t _ _ ht (hx.2.1 _ _ _ huv huz hn),?_⟩
      · change layer q t (x u v) ≤ 2
        unfold layer
        split <;> split <;> omega
      · intro i hi j hj
        change layer q t (x i j)=layer q t (h i)
        rw [hx.2.2 i hi j hj]
    · by_cases hodd : q%2=1
      · apply Nat.mul_le_mul_left
        apply price_le
        refine ⟨fun u v huv => ⟨?_,middle_pair q _ _ hodd (hx.1 _ _ huv).2⟩,
          fun u v z huv huz hne => middle_pair q _ _ hodd (hx.2.1 _ _ _ huv huz hne),?_⟩
        · change middle q (x u v) ≤ 1
          unfold middle
          split <;> omega
        · intro i hi j hj
          change middle q (x i j)=middle q (h i)
          rw [hx.2.2 i hi j hj]
      · simp [show q%2=0 by omega]

section Binary

variable {G : SimpleGraph (V n)} {w : Edge n → Nat}

noncomputable def bin (G : SimpleGraph (V n)) (w : Edge n → ℕ) (S : Finset (V n)) := price G w 1 (pin S)

lemma bin_eq (hn : 3≤n) (hG : G.Connected) (hw : ∀ e∈edges G,0<w e)
    {S : Finset (V n)} (hS : S⊆leaves G) :
    bin G w S = (∑ e∈edges G,w e) + ∑ t∈range ((edges G).sup w),D (active (edges G) w t) S := by
  obtain ⟨hX,hM⟩ := main hn G hG w hw S hS
  exact min_fee hX (fun x hx => (hM x hx).1)

noncomputable def busy (A : Finset (Edge n)) (u : V n) : Prop :=
  (cell A u).card ≤ (inside A (cell A u)).card

noncomputable def coupled (A : Finset (Edge n)) (u v : V n) : Prop :=
  ¬busy A u ∧ Reach A u v

lemma cell_mem_cells (A : Finset (Edge n)) (u : V n) : cell A u ∈ cells A :=
  mem_image_of_mem _ (mem_univ _)

lemma comp_spans (A : Finset (Edge n)) (U : Finset (V n)) (hU : U∈cells A) :
    U.card ≤ (inside A U).card+1 := by
  obtain ⟨u,hu⟩ : U.Nonempty := by
    obtain ⟨u,_,rfl⟩ := mem_image.1 hU
    exact ⟨u,mem_cell.2 .refl⟩
  have h₁ := edge_growth A U hU {u} (singleton_subset_iff.2 hu) ⟨u,mem_singleton_self _⟩
  have h₂ := card_le_card (filter_subset (fun (e : Edge n) => e.1∉({u}:Finset _) ∨
    e.2∉({u}:Finset _)) (inside A U))
  rw [card_sdiff_of_subset (singleton_subset_iff.2 hu),card_singleton] at h₁
  omega

noncomputable def afterFirst (S : Finset (V n)) : Finset (V n) :=
  @Finset.filter _ (fun i => ∃ j∈S,j < i) (fun _ => Classical.propDecidable _) S

lemma mem_afterFirst {S : Finset (V n)} {u : V n} :
    u∈afterFirst S ↔ u∈S ∧ ∃ j∈S,j < u :=
  @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _

lemma leftovers (S : Finset (V n)) : (afterFirst S).card=S.card-1 := by
  classical
  by_cases he : S.Nonempty
  · let a := S.min' he
    have hEq : afterFirst S=S.erase a := by
      ext i
      rw [mem_afterFirst,mem_erase]
      constructor
      · rintro ⟨hi,j,hj,hlt⟩
        exact ⟨fun heq => (not_lt_of_ge (min'_le _ _ hj)) (show j<a from heq ▸ hlt),hi⟩
      · rintro ⟨hne,hi⟩
        exact ⟨hi,a,min'_mem _ _,lt_of_le_of_ne (min'_le _ _ hi) hne.symm⟩
    rw [hEq,card_erase_of_mem (min'_mem _ _)]
  · rw [not_nonempty_iff_eq_empty.1 he]
    simp [afterFirst]

noncomputable def yes (p : Prop) : Nat := @ite Nat p (Classical.propDecidable p) 1 0

lemma yes_if (p : Prop) [Decidable p] : yes p=(if p then 1 else 0) := by
  by_cases h : p <;> simp [yes,h]

lemma deficit_extra (A : Finset (Edge n)) (S : Finset (V n)) :
    D A S = D A ∅ + (∑ i∈S, yes (busy A i)) +
      (∑ i∈S, yes (∃ j∈S, j < i ∧ coupled A i j)) := by
  classical
  let C := cells A
  let T (U : Finset (V n)) := (inside A U).card
  let f (i : V n) : ℕ := yes (busy A i)
  let g (i : V n) : ℕ := yes (∃ j∈S,j < i ∧ coupled A i j)
  have hSum (F : V n → Nat) : ∑ i∈S,F i = ∑ U∈C,∑ i∈S∩U,F i := by
    refine (sum_fiberwise_of_maps_to (g := cell A) (t := C) (s := S)
      (fun i _ => cell_mem_cells A i) F).symm.trans ?_
    apply sum_congr rfl
    intro U hU
    congr 1
    ext i
    simp [cell_key hU]
  change D A S = D A ∅+(∑ i∈S,f i)+(∑ i∈S,g i)
  rw [hSum f,hSum g]
  unfold D
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro U hU
  have hT := comp_spans A U hU
  have busy_iff (i : V n) (hi : i∈U) : busy A i ↔ U.card≤T U := by
    unfold busy
    rw [(cell_key hU i).2 hi]
  have same (i j : V n) (hi : i∈U) : Reach A i j ↔ j∈U := by
    rw [← mem_cell,(cell_key hU i).2 hi]
  by_cases hB : U.card≤T U
  · have he : ∑ i∈S∩U,f i=(S∩U).card := by
      calc
        _ = ∑ _i∈S∩U,(1:Nat) := sum_congr rfl fun i hi =>
          by simp [f,yes,(busy_iff i (mem_inter.1 hi).2).2 hB]
        _ = _ := by simp
    have he' : ∑ i∈S∩U,g i=0 := by
      apply sum_eq_zero
      intro i hi
      have hb := (busy_iff i (mem_inter.1 hi).2).2 hB
      simp [g,yes,coupled,hb]
    rw [he,he']
    simp only [empty_inter,card_empty,Nat.add_zero]
    change T U+(S∩U).card-U.card=(T U-U.card)+(S∩U).card
    omega
  · have he : ∑ i∈S∩U,f i=0 := by
      apply sum_eq_zero
      intro i hi
      simp [f,yes,busy_iff i (mem_inter.1 hi).2,hB]
    have he' : ∑ i∈S∩U,g i=(S∩U).card-1 := by
      rw [← leftovers (S∩U),afterFirst,card_filter]
      apply sum_congr rfl
      intro i hi
      have nb : ¬busy A i := (busy_iff i (mem_inter.1 hi).2).not.2 hB
      have eq : (∃ j∈S,j < i ∧ coupled A i j) ↔ ∃ j∈S∩U,j < i := by
        simp only [coupled,nb,not_false_eq_true,true_and,mem_inter,same i _ (mem_inter.1 hi).2]
        exact ⟨fun ⟨j,hj,he,hf⟩ => ⟨j,⟨hj,hf⟩,he⟩,fun ⟨j,⟨hj,hf⟩,he⟩ => ⟨j,hj,he,hf⟩⟩
      by_cases he : ∃ j∈S∩U,j < i <;> simp [g,yes,eq,he]
    rw [he,he']
    simp only [empty_inter,card_empty,Nat.add_zero]
    change T U+(S∩U).card-U.card=(T U-U.card)+((S∩U).card-1)
    change U.card ≤ T U+1 at hT
    omega

lemma reach_mono {A B : Finset (Edge n)} (h : A⊆B) {u v : V n} (he : Reach A u v) : Reach B u v := by
  induction he with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨e,he,hj⟩ := he
    exact ih.tail ⟨e,h he,hj⟩

lemma coupled_order (E : Finset (Edge n)) (w : Edge n → ℕ)
    {u v z : V n} {s t : ℕ} (hst : s≤t)
    (hs : coupled (active E w s) u v) (ht : coupled (active E w t) u z) :
    coupled (active E w s) u z := by
  refine ⟨hs.1,reach_mono ?_ ht.2⟩
  intro e he
  obtain ⟨hE,hW⟩ := ma.mp he
  exact ma.mpr ⟨hE,hst.trans_lt hW⟩

lemma nested_union {α β : Type} [DecidableEq β] (I : Finset α) (F : α → Finset β)
    (h : ∀ i∈I,∀ j∈I,F i⊆F j ∨ F j⊆F i) :
    (I.biUnion F).card = I.sup (fun i => (F i).card) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hni ih =>
    have hi := ih (fun a ha b hb => h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
    rw [biUnion_insert,sup_insert,← hi]
    by_cases he : F i⊆I.biUnion F
    · rw [union_eq_right.2 he,max_eq_right (card_le_card he)]
    · have hF : I.biUnion F⊆F i := by
        intro v hv
        obtain ⟨j,hj,hv⟩ := mem_biUnion.1 hv
        have ht := h i (mem_insert_self _ _) j (mem_insert_of_mem hj)
        rcases ht with ht|ht
        · exact (he (ht.trans (fun x hx => mem_biUnion.2 ⟨j,hj,hx⟩))).elim
        · exact ht hv
      rw [union_eq_left.2 hF,max_eq_left (card_le_card hF)]

noncomputable def busyCount (E : Finset (Edge n)) (w : Edge n → ℕ) (i : V n) :=
  (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
   ((range (E.sup w)).filter (fun t => busy (active E w t) i)).card)

noncomputable def coupleTimes (E : Finset (Edge n)) (w : Edge n → ℕ) (i j : V n) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  (range (E.sup w)).filter (fun t => coupled (active E w t) i j)

lemma couple_symm (E : Finset (Edge n)) (w : Edge n → ℕ) (i j : V n) :
    coupleTimes E w i j = coupleTimes E w j i := by
  classical
  have hh (t : Nat) (i j : V n) (h : coupled (active E w t) i j) : coupled (active E w t) j i := by
    have he := cell_eq h.2
    refine ⟨?_,reach_sym h.2⟩
    unfold busy
    rw [← he]
    exact h.1
  ext t
  rw [coupleTimes,coupleTimes,mem_filter,mem_filter]
  exact and_congr_right (fun _ => ⟨hh t i j,hh t j i⟩)

lemma bin_formula (hn : 3 ≤ n) (hG : G.Connected) (hw : ∀ e∈edges G,0 < w e)
    (S : Finset (V n)) (hS : S⊆leaves G) :
    bin G w S = bin G w ∅ + ∑ i∈S,
      (busyCount (edges G) w i + (S.filter (fun j => j < i)).sup (fun j => (coupleTimes (edges G) w i j).card)) := by
  classical
  let E := edges G
  have hf (i : V n) : ((S.filter (fun j => j < i)).biUnion (coupleTimes E w i)).card =
      ∑ t∈range (E.sup w), yes (∃ j∈S, j < i ∧ coupled (active E w t) i j) := by
    have hh : (S.filter (fun j => j < i)).biUnion (coupleTimes E w i) =
        (range (E.sup w)).filter (fun t => ∃ j∈S, j < i ∧ coupled (active E w t) i j) := by
      ext t
      simp only [mem_biUnion,coupleTimes,mem_filter]
      exact ⟨fun ⟨j,⟨hS,hlt⟩,hT,hC⟩ => ⟨hT,j,hS,hlt,hC⟩,
        fun ⟨hT,j,hS,hlt,hC⟩ => ⟨j,⟨hS,hlt⟩,hT,hC⟩⟩
    rw [hh,card_filter]
    apply sum_congr rfl
    intro t _
    exact (yes_if _).symm
  have hnested (i : V n) : ∀ j∈S.filter (fun j => j < i), ∀ u∈S.filter (fun j => j < i),
      coupleTimes E w i j ⊆ coupleTimes E w i u ∨ coupleTimes E w i u ⊆ coupleTimes E w i j := by
    intro j hj u hu
    by_contra! H
    have wit (X Y : Finset Nat) (hn : ¬ X⊆Y) : ∃ a∈X,a∉Y := by
      by_contra! hh
      exact hn hh
    obtain ⟨s,hs,hs'⟩ := wit _ _ H.1
    obtain ⟨t,ht,ht'⟩ := wit _ _ H.2
    simp only [coupleTimes,mem_filter] at hs hs' ht ht'
    rcases le_total s t with he|he
    · exact hs' ⟨hs.1,coupled_order E w he hs.2 ht.2⟩
    · exact ht' ⟨ht.1,coupled_order E w he ht.2 hs.2⟩
  rw [bin_eq hn hG hw hS,bin_eq hn hG hw (empty_subset _)]
  have hExp : (∑ t∈range (E.sup w), D (active E w t) S) =
      ∑ t∈range (E.sup w), ((D (active E w t) ∅ +
        (∑ i∈S,yes (busy (active E w t) i))) +
        (∑ i∈S,yes (∃ j∈S,j < i ∧ coupled (active E w t) i j))) :=
    sum_congr rfl (fun t _ => deficit_extra _ _)
  change (∑ e∈E,w e)+(∑ t∈range (E.sup w),D (active E w t) S) =
    ((∑ e∈E,w e)+(∑ t∈range (E.sup w),D (active E w t) ∅)) +
      ∑ i∈S,(busyCount E w i+(S.filter (fun j => j < i)).sup (fun j => (coupleTimes E w i j).card))
  rw [hExp,sum_add_distrib,sum_add_distrib]
  simp only [add_assoc]
  congr 1
  rw [sum_comm (s := range (E.sup w)) (t := S), sum_comm (s := range (E.sup w)) (t := S),
    ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [← hf i,nested_union _ _ (hnested i), busyCount,card_filter]
  congr 1

lemma bin_single (hn : 3 ≤ n) (hG : G.Connected) (hw : ∀ e∈edges G,0<w e)
    {i : V n} (hi : i∈leaves G) :
    bin G w {i} = bin G w ∅ + busyCount (edges G) w i := by
  have h := bin_formula hn hG hw {i} (singleton_subset_iff.2 hi)
  have he : ({i}:Finset (V n)).filter (fun j => j < i)=∅ := by
    ext j
    simp
    intro h
    exact h.symm.le
  simpa [he] using h

lemma bin_pair (hn : 3 ≤ n) (hG : G.Connected) (hw : ∀ e∈edges G,0 < w e)
    {i j : V n} (hi : i∈leaves G) (hj : j∈leaves G) (hlt : j < i) :
    bin G w {i,j} = bin G w ∅ + busyCount (edges G) w i + busyCount (edges G) w j +
        (coupleTimes (edges G) w i j).card := by
  classical
  have he := bin_formula hn hG hw {i,j} (insert_subset hi (singleton_subset_iff.2 hj))
  have F₁ : ({i,j} : Finset (V n)).filter (fun a => a < i) = {j} := by
    ext a
    simp only [mem_insert,mem_singleton,mem_filter]
    exact ⟨fun ⟨h,ha⟩ => h.resolve_left (fun he => (lt_irrefl i) (he ▸ ha)),
      fun he => ⟨Or.inr he,he.symm ▸ hlt⟩⟩
  have F₂ : ({i,j} : Finset (V n)).filter (fun a => a < j) = ∅ := by
    ext a
    simp only [mem_filter,mem_insert,mem_singleton,notMem_empty,iff_false]
    rintro ⟨h|h,ha⟩
    · exact hlt.not_gt (h ▸ ha)
    · exact (lt_irrefl j) (h ▸ ha)
  rw [sum_pair hlt.ne.symm,F₁,F₂,sup_singleton,sup_empty] at he
  simpa only [bot_eq_zero,add_zero,zero_add,add_comm,add_left_comm,add_assoc] using he

noncomputable def pairBonus (G : SimpleGraph (V n)) (w : Edge n → ℕ) (i j : V n) :=
  bin G w {i,j} + bin G w ∅ - (bin G w {i} + bin G w {j})

lemma binary_price (hn : 3 ≤ n) (hG : G.Connected) (hw : ∀ e∈edges G,0 < w e)
    {S : Finset (V n)} (hS : S⊆leaves G) :
    bin G w S = bin G w ∅ + ∑ i∈S,
      ((bin G w {i}-bin G w ∅) + (S.filter (fun j => j < i)).sup (pairBonus G w i)) := by
  classical
  rw [bin_formula hn hG hw S hS]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [bin_single hn hG hw (hS hi),Nat.add_sub_cancel_left]
  congr 1
  apply sup_congr rfl
  intro j hj
  have hJ := mem_filter.1 hj
  unfold pairBonus
  rw [bin_pair hn hG hw (hS hi) (hS hJ.1) hJ.2,bin_single hn hG hw (hS hi),
    bin_single hn hG hw (hS hJ.1)]
  omega

end Binary

section Doubled

variable {G : SimpleGraph (V n)} {w : Edge n → Nat}

def pins (C H : Finset (V n)) (v : V n) : Nat :=
  if v∈H then 2 else if v∈C then 1 else 0

structure Zone (G : SimpleGraph (V n)) (C : Finset (V n)) (i : V n) where
  U : Finset (V n)
  p : V n → V n
  root : i∈U
  exclude : ∀ u∈U, u∈C → u=i
  step : ∀ u∈U, u≠i → G.Adj u (p u) ∧ p u∈U
  nomut : ∀ u∈U, ∀ v∈U, u≠i → v≠i → p u=v → p v≠u

namespace Zone

variable {C : Finset (V n)} {i j : V n}

abbrev points (Z : Zone G C i) (u v : V n) := u∈Z.U ∧ u≠i ∧ Z.p u=v

def factor (Z : Zone G C i) (e : Edge n) : Nat :=
  if Z.points e.1 e.2 ∨ Z.points e.2 e.1 then 0
  else (if e.1∈Z.U then 1 else 0)+(if e.2∈Z.U then 1 else 0)

noncomputable def tax (Z : Zone G C i) (w : Edge n → Nat) :=
  ∑ e∈edges G,w e*Z.factor e

lemma step_end {Z : Zone G C i} {u v : V n} (h : Z.points u v) : v∈Z.U := by
  rw [← h.2.2]
  exact (Z.step u h.1 h.2.1).2

lemma trim_exists (Z : Zone G C i) (S : Finset (V n)) (hi : i∉S)
    (hpath : ∀ u∈Z.U, Relation.ReflTransGen Z.points u i) :
    ∃ Y : Zone G C i, Y.U⊆Z.U \ S ∧ Y.p=Z.p ∧
      (∀ u v, Z.points u v → v∈Y.U → u∉S → u∈Y.U) ∧
      (∀ u∈Y.U, Relation.ReflTransGen Y.points u i) := by
  classical
  let R (u v : V n) := Z.points u v ∧ u∉S ∧ v∉S
  let T := Z.U.filter (fun u => u∉S ∧ Relation.ReflTransGen R u i)
  have memT (u : V n) : u∈T ↔ u∈Z.U ∧ u∉S ∧ Relation.ReflTransGen R u i := by simp [T]
  have root : i∈T := (memT _).2 ⟨Z.root,hi,.refl⟩
  have step (u : V n) (hu : u∈T) (hne : u≠i) : G.Adj u (Z.p u) ∧ Z.p u∈T := by
    obtain ⟨hu,hNS,hR⟩ := (memT _).1 hu
    rcases Relation.ReflTransGen.cases_head hR with eq|⟨v,h₁,h₂⟩
    · exact (hne eq).elim
    · obtain ⟨hp,hU⟩ := Z.step u hu hne
      refine ⟨hp,(memT _).2 ⟨hU,?_⟩⟩
      exact h₁.1.2.2.symm ▸ ⟨h₁.2.2,h₂⟩
  let Y : Zone G C i := ⟨T,Z.p,root,fun u hu => Z.exclude u ((memT _).1 hu).1,
    step,fun u hu v hv => Z.nomut u ((memT _).1 hu).1 v ((memT _).1 hv).1⟩
  refine ⟨Y,fun u hu => mem_sdiff.2 ⟨((memT _).1 hu).1,((memT _).1 hu).2.1⟩,rfl,
    fun u v hp hv hU => (memT _).2 ⟨hp.1,hU,?_⟩,?_⟩
  · obtain ⟨_,hv',hP⟩ := (memT _).1 hv
    exact Relation.ReflTransGen.head ⟨hp,hU,hv'⟩ hP
  · intro u hu
    obtain ⟨hU,hS,hR⟩ := (memT _).1 hu
    clear hpath
    have go (v : V n) (hv : v∈T) (h : Relation.ReflTransGen R u v) :
        Relation.ReflTransGen Y.points u v := by
      induction h with
      | refl => exact .refl
      | @tail v t h hp ih =>
        obtain ⟨hp1,hp2,hp3⟩ := hp
        have hV : v∈T := (memT _).2 ⟨hp1.1,hp2,
          Relation.ReflTransGen.head ⟨hp1,hp2,hp3⟩ ((memT _).1 hv).2.2⟩
        exact (ih hV).tail ⟨hV,hp1.2.1,hp1.2.2⟩
    exact go i root hR

lemma excluded_root (Z : Zone G C i) {j : V n} (hj : j∈C) (hne : j≠i) : j∉Z.U :=
  fun hm => hne (Z.exclude _ hm hj)

lemma pair_factor (A : Zone G C i) (B : Zone G C j)
    (A' : Zone G C i) (B' : Zone G C j)
    (hA : A'.U⊆A.U\B.U) (hpA : A'.p=A.p)
    (hB : B'.U⊆B.U\A.U) (hpB : B'.p=B.p)
    (ca : ∀ u v, A.points u v → v∈A'.U → u∉B.U → u∈A'.U)
    (cb : ∀ u v, B.points u v → v∈B'.U → u∉A.U → u∈B'.U)
    (e : Edge n) : A'.factor e+B'.factor e ≤ A.factor e+B.factor e := by
  have local_bound (k : V n) (Z : Zone G C k) (Y : Zone G C k) (S : Finset (V n))
      (hs : Y.U⊆Z.U\S) (hp : Y.p=Z.p)
      (hc : ∀ u v, Z.points u v → v∈Y.U → u∉S → u∈Y.U) :
      Y.factor e ≤ Z.factor e ∨
        (Y.factor e=1 ∧ Z.factor e=0 ∧
          ((e.1∈Z.U ∧ e.2∈Z.U ∧ e.1∈S ∧ e.2∉S) ∨
           (e.1∈Z.U ∧ e.2∈Z.U ∧ e.2∈S ∧ e.1∉S))) := by
    have sub (x : V n) (hh : x∈Y.U) : x∈Z.U := (mem_sdiff.1 (hs hh)).1
    by_cases h : Z.points e.1 e.2 ∨ Z.points e.2 e.1
    · have caseDir (u v : V n) (hh : Z.points u v)
          (hne : ¬Y.points u v) :
          u∉Y.U ∧ (v∈Y.U → u∈S) := by
        have H : u∉Y.U := fun hh' => hne ⟨hh',hh.2.1,hp.symm ▸ hh.2.2⟩
        exact ⟨H,fun hv => by by_contra! hx; exact H (hc _ _ hh hv hx)⟩
      unfold factor
      rw [if_pos h]
      by_cases hy : Y.points e.1 e.2 ∨ Y.points e.2 e.1
      · simp [hy]
      push Not at hy
      rw [if_neg (not_or.2 hy)]
      rcases h with hh|hh
      · obtain ⟨h₁,hC⟩ := caseDir _ _ hh hy.1
        by_cases hv : e.2∈Y.U
        · exact Or.inr ⟨by simp [h₁,hv],rfl,Or.inl
            ⟨hh.1,step_end hh,hC hv,(mem_sdiff.1 (hs hv)).2⟩⟩
        · simp [h₁,hv]
      · obtain ⟨h₁,hC⟩ := caseDir _ _ hh hy.2
        by_cases hv : e.1∈Y.U
        · exact Or.inr ⟨by simp [h₁,hv],rfl,Or.inr
            ⟨step_end hh,hh.1,hC hv,(mem_sdiff.1 (hs hv)).2⟩⟩
        · simp [h₁,hv]
    · left
      unfold factor
      rw [if_neg h]
      by_cases hy : Y.points e.1 e.2 ∨ Y.points e.2 e.1
      · simp [hy]
      rw [if_neg hy]
      have hh (u : V n) : (if u∈Y.U then 1 else 0) ≤ (if u∈Z.U then (1:Nat) else 0) := by
        by_cases h : u∈Y.U <;> simp [h,sub _]
      exact add_le_add (hh _) (hh _)
  have compensation (Z W : Finset (V n)) (T : Zone G C i)
      (hTZ : T.U⊆W\Z) (h : (e.1∈Z ∧ e.2∈Z ∧ e.1∈W ∧ e.2∉W) ∨
        (e.1∈Z ∧ e.2∈Z ∧ e.2∈W ∧ e.1∉W)) : T.factor e=0 := by
    have hr : e.1∈Z ∧ e.2∈Z := h.elim (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩)
    have h1 : e.1∉T.U := fun he => (mem_sdiff.1 (hTZ he)).2 hr.1
    have h2 : e.2∉T.U := fun he => (mem_sdiff.1 (hTZ he)).2 hr.2
    simp [factor,points,h1,h2]
  have cross_factor (i : V n) (Z : Zone G C i)
      (hh : (e.1∈Z.U ∧ e.2∉Z.U) ∨ (e.2∈Z.U ∧ e.1∉Z.U)) : Z.factor e=1 := by
    rcases hh with ⟨h,h'⟩|⟨h,h'⟩
    · have hn : ¬Z.points e.1 e.2 := fun he => h' (step_end he)
      have hn' : ¬Z.points e.2 e.1 := fun he => h' he.1
      simp [factor,h,h',hn,hn']
    · have hn : ¬Z.points e.2 e.1 := fun he => h' (step_end he)
      have hn' : ¬Z.points e.1 e.2 := fun he => h' he.1
      simp [factor,h,h',hn,hn']
  rcases local_bound i A A' B.U hA hpA ca with ha|⟨ha,ha₀,ha₂⟩
  · have lb := local_bound j B B' A.U hB hpB cb
    rcases lb with hb|⟨hb,hb₀,hb₂⟩
    · exact add_le_add ha hb
    · have hAz := compensation B.U A.U A' hA hb₂
      have hAo := cross_factor i A (hb₂.imp (fun t => t.2.2) (fun t => t.2.2))
      omega
  · have hBz : B'.factor e=0 := by
      have hz : e.1∈A.U ∧ e.2∈A.U := ha₂.elim (fun t => ⟨t.1,t.2.1⟩) (fun t => ⟨t.1,t.2.1⟩)
      have h1 : e.1∉B'.U := fun he => (mem_sdiff.1 (hB he)).2 hz.1
      have h2 : e.2∉B'.U := fun he => (mem_sdiff.1 (hB he)).2 hz.2
      simp [factor,points,h1,h2]
    have hBo := cross_factor j B (ha₂.imp (fun t => t.2.2) (fun t => t.2.2))
    omega

end Zone

lemma singleton_sum {α : Type} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    {p : α} (hp : p∈S) (h : ∀ u∈S,u≠p → f u=0) : (∑ u∈S,f u)=f p :=
  sum_eq_single p h (fun hh => (hh hp).elim)

def CoverZones (G : SimpleGraph (V n)) (C H : Finset (V n)) :=
  ∀ i : ↥H, Zone G C i.val

def Separate {C H : Finset (V n)} (Z : CoverZones G C H) : Prop :=
  ∀ i j, i≠j → Disjoint (Z i).U (Z j).U

lemma realize_zones (hn : 3 ≤ n) (hG : G.Connected) {C H : Finset (V n)}
    (hCH : H⊆C) (hC : C⊆leaves G) (w : Edge n → ℕ)
    (Z : CoverZones G C H) (hd : Separate Z) :
    price G w 2 (pins C H) ≤ 2*(∑ e∈edges G,w e) + ∑ i : ↥H,(Z i).tax w := by
  classical
  let mark (u : V n) := ∃ i : ↥H, u∈(Z i).U
  let zero (u : V n) := u∈leaves G ∧ u∉C
  let low (u v : V n) := (∃ i : ↥H, (Z i).points u v) ∨ (¬mark u ∧ zero u ∧ G.Adj u v)
  let x (u v : V n) := if low u v then 0 else if mark u ∨ low v u then 2 else 1
  have unique {u : V n} {i j : ↥H} (hi : u∈(Z i).U) (hj : u∈(Z j).U) : i=j := by
    by_contra h
    exact disjoint_left.1 (hd _ _ h) hi hj
  have aLow (u v : V n) (h : low u v) : G.Adj u v := by
    rcases h with ⟨i,hi⟩|⟨_,_,h⟩
    · rw [← hi.2.2]
      exact ((Z i).step _ hi.1 hi.2.1).1
    · exact h
  have low_one (u v t : V n) (hv : low u v) (ht : low u t) : v=t := by
    rcases hv with ⟨i,hi⟩|⟨hn,hz,hAdj⟩ <;> rcases ht with ⟨j,hj⟩|⟨hk,hz',hAdj'⟩
    · have e := unique hi.1 hj.1
      subst j
      exact hi.2.2.symm.trans hj.2.2
    · exact (hk ⟨i,hi.1⟩).elim
    · exact (hn ⟨j,hj.1⟩).elim
    · exact leaf_one hz.1 hAdj hAdj'
  have no_both (u v : V n) (hu : low u v) (hv : low v u) : False := by
    rcases hu with ⟨i,hi⟩|⟨hm,hz,hAdj⟩ <;> rcases hv with ⟨j,hj⟩|⟨hk,hz',hAdj'⟩
    · have e := unique (Zone.step_end hi) hj.1
      subst j
      exact (Z i).nomut _ hi.1 _ hj.1 hi.2.1 hj.2.1 hi.2.2 hj.2.2
    · exact hk ⟨i,Zone.step_end hi⟩
    · exact hm ⟨j,Zone.step_end hj⟩
    · exact no_two_leaves hn hG hAdj hz.1 hz'.1
  have vlegal : Legal G 2 (pins C H) x := by
    refine ⟨?_,?_,?_⟩
    · intro u v hAdj
      by_cases h₁ : low u v
      · have h₂ : ¬low v u := no_both u v h₁
        simp [x,h₁,h₂]
      · by_cases h₂ : low v u
        · simp [x,h₁,h₂]
        · by_cases hm : mark u <;> by_cases hm' : mark v <;> simp [x,h₁,h₂,hm,hm']
    · intro u v t hv ht hne
      by_cases mh : mark u
      · by_cases h₁ : low u v
        · have h₂ : ¬low u t := fun ht => hne (low_one _ _ _ h₁ ht)
          simp [x,h₁,h₂,mh]
        · by_cases h₂ : low u t <;> simp [x,h₁,h₂,mh]
      · have h₁ : ¬low u v := by
          rintro (⟨i,hi⟩|⟨_,hz,_⟩)
          · exact mh ⟨i,hi.1⟩
          · exact hne (leaf_one hz.1 hv ht)
        have h₂ : ¬low u t := by
          rintro (⟨i,hi⟩|⟨_,hz,_⟩)
          · exact mh ⟨i,hi.1⟩
          · exact hne (leaf_one hz.1 hv ht)
        by_cases h₃ : low v u <;> by_cases h₄ : low t u <;> simp [x,h₁,h₂,h₃,h₄,mh]
    · intro u hu v hv
      by_cases hh : u∈H
      · let i : ↥H := ⟨u,hh⟩
        have hu' : mark u := ⟨i,(Z i).root⟩
        have hz : ¬low u v := by
          rintro (⟨j,hj⟩|⟨hj,_,_⟩)
          · exact hj.2.1 ((Z j).exclude _ hj.1 (hCH hh))
          · exact hj hu'
        simp [x,pins,hh,hu',hz]
      · by_cases hc : u∈C
        · have hm : ¬mark u := by
            rintro ⟨i,hi⟩
            exact hh (((Z i).exclude _ hi hc).symm ▸ i.property)
          have hu' : ¬low u v := by
            rintro (⟨i,hi⟩|⟨_,h,_⟩)
            · exact hm ⟨i,hi.1⟩
            · exact h.2 hc
          have hv' : ¬low v u := by
            rintro (⟨i,hi⟩|⟨_,h,_⟩)
            · exact hm ⟨i,Zone.step_end hi⟩
            · exact no_two_leaves hn hG hv hu h.1
          simp [x,pins,hh,hc,hm,hu',hv']
        · have he : low u v := by
            by_cases hm : mark u
            · obtain ⟨i,hi⟩ := hm
              have hne : u≠i.val := fun he => hh (he.symm ▸ i.property)
              exact Or.inl ⟨i,hi,hne,leaf_one hu ((Z i).step _ hi hne).1 hv⟩
            · exact Or.inr ⟨hm,⟨hu,hc⟩,hv⟩
          simp [x,pins,hh,hc,he]
  refine (price_le vlegal).trans ?_
  unfold fee Zone.tax
  rw [Finset.mul_sum,sum_comm,← sum_add_distrib]
  apply sum_le_sum
  intro e he
  rw [mul_comm 2,← Finset.mul_sum,← mul_add]
  apply Nat.mul_le_mul_left
  by_cases h1 : low e.1 e.2
  · have h2 : ¬low e.2 e.1 := no_both _ _ h1
    simp [x,h1,h2]
  by_cases h2 : low e.2 e.1
  · simp [x,h2,h1]
  have eq (u v : V n) (h₁ : ¬low u v) (h₂ : ¬low v u) :
      x u v = 1 + if mark u then 1 else 0 := by
    by_cases h : mark u <;> simp [x,h₁,h₂,h]
  rw [eq _ _ h1 h2, eq _ _ h2 h1]
  have eq' (u : V n) : (∑ i : ↥H, (if u∈(Z i).U then 1 else 0)) = if mark u then 1 else 0 := by
    by_cases h : mark u
    · obtain ⟨i,hi⟩ := h
      have hu : mark u := ⟨i,hi⟩
      rw [if_pos hu,singleton_sum univ _ (mem_univ i)]
      · simp [hi]
      · intro j _ hne
        have hm : u∉(Z j).U := fun hj => hne (unique hj hi)
        simp [hm]
    · have hu (i : ↥H) : u∉(Z i).U := fun hi => h ⟨i,hi⟩
      simp [hu,h]
  have hfac (i : ↥H) : (Z i).factor e =
      (if e.1∈(Z i).U then 1 else 0)+(if e.2∈(Z i).U then 1 else 0) := by
    exact if_neg (not_or.2 ⟨fun h => h1 (Or.inl ⟨i,h⟩),fun h => h2 (Or.inl ⟨i,h⟩)⟩)
  simp_rw [hfac]
  rw [sum_add_distrib,eq',eq']
  omega

lemma terminal_unique {α : Type} {R : α → α → Prop} (hf : ∀ u v z, R u v → R u z → v=z)
    {u v w : α} (hv : ∀ t, ¬R v t) (hw : ∀ t, ¬R w t)
    (h₁ : Relation.ReflTransGen R u v) (h₂ : Relation.ReflTransGen R u w) : v=w := by
  induction h₁ using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases Relation.ReflTransGen.cases_head h₂ with e|⟨t,h,_⟩
    · exact e
    · exact (hv t h).elim
  | @head a b hab hrest ih =>
    rcases Relation.ReflTransGen.cases_head h₂ with e|⟨t,hat,htw⟩
    · subst w
      exact (hw _ hab).elim
    · have he := hf _ _ _ hab hat
      subst t
      exact ih htw

lemma extract_zones {C H : Finset (V n)} (hCH : H⊆C) (hC : C⊆leaves G)
    (x : V n → V n → Nat) (hx : Legal G 2 (pins C H) x) :
    ∃ Z : CoverZones G C H, Separate Z ∧
        (∀ i u, u∈(Z i).U → Relation.ReflTransGen (Z i).points u i.val) ∧
        2*(∑ e∈edges G,w e) + ∑ i : ↥H,(Z i).tax w ≤ fee (edges G) w x := by
  classical
  let low (u v : V n) := G.Adj u v ∧ x u v=0
  have fun_low (u v z : V n) (hv : low u v) (hz : low u z) : v=z := by
    by_contra h
    have he := hx.2.1 _ _ _ hv.1 hz.1 h
    rw [hv.2,hz.2] at he
    omega
  have none (u : V n) (hu : u∈C) (v : V n) : ¬low u v := by
    rintro ⟨he,hz⟩
    have hPin := hx.2.2 _ (hC hu) _ he
    by_cases h : u∈H <;> simp [pins,h,hu,hz] at hPin
  let U (i : ↥H) : Finset (V n) := univ.filter (fun u => Relation.ReflTransGen low u i.val)
  have mU (i : ↥H) (u : V n) : u∈U i ↔ Relation.ReflTransGen low u i.val := by simp [U]
  have exclude (i : ↥H) (u : V n) (hu : u∈U i) (hc : u∈C) : u=i.val := by
    rcases Relation.ReflTransGen.cases_head ((mU i u).1 hu) with e|⟨v,he,_⟩
    · exact e
    · exact (none u hc v he).elim
  have next (i : ↥H) (u : V n) (hu : u∈U i) (hne : u≠i.val) :
      ∃ v, low u v ∧ v∈U i := by
    rcases Relation.ReflTransGen.cases_head ((mU i u).1 hu) with e|⟨v,hv,he⟩
    · exact (hne e).elim
    · exact ⟨v,hv,(mU i v).2 he⟩
  let p (i : ↥H) (u : V n) :=
    if h : u∈U i ∧ u≠i.val then Classical.choose (next i u h.1 h.2) else i.val
  have vp (i : ↥H) (u : V n) (hu : u∈U i) (hne : u≠i.val) :
      low u (p i u) ∧ p i u∈U i := by
    rw [show p i u = Classical.choose (next i u hu hne) from
      dif_pos (show u∈U i ∧ u≠i.val from ⟨hu,hne⟩)]
    exact Classical.choose_spec (next i u hu hne)
  let Z (i : ↥H) : Zone G C i.val :=
    ⟨U i,p i,(mU i _).2 .refl,exclude i,
      fun u hu he => ⟨(vp i u hu he).1.1,(vp i u hu he).2⟩,
      fun u hu v hv hne hn he he' => by
        have h₁ := (vp i u hu hne).1
        have h₂ := (vp i v hv hn).1
        rw [he] at h₁
        rw [he'] at h₂
        have hBound := (hx.1 _ _ h₁.1).2
        rw [h₁.2,h₂.2] at hBound
        omega⟩
  have sep : Separate Z := by
    intro i j hne
    apply disjoint_left.2
    intro u hi hj
    exact hne (Subtype.ext (terminal_unique fun_low (none _ (hCH i.property))
      (none _ (hCH j.property)) ((mU i u).1 hi) ((mU j u).1 hj)))
  have path (i : ↥H) (u : V n) (hu : u∈U i) : Relation.ReflTransGen (Z i).points u i.val := by
    have hh := (mU i u).1 hu
    have go (v : V n) (hV : v∈U i) (h : Relation.ReflTransGen low u v) :
        Relation.ReflTransGen (Z i).points u v := by
      induction h with
      | refl => exact .refl
      | @tail a b htr hstep ih =>
        have ha : a∈U i := (mU i a).2 (Relation.ReflTransGen.head hstep ((mU i b).1 hV))
        have han : a≠i.val := fun e => none _ (hCH i.property) _ (e ▸ hstep)
        have he := fun_low _ _ _ (vp i a ha han).1 hstep
        exact (ih ha).tail ⟨ha,han,he⟩
    exact go i.val (Z i).root hh
  refine ⟨Z,sep,path,?_⟩
  let mark (u : V n) := ∃ i : ↥H, u∈U i
  have unique {u : V n} {i j : ↥H} (hi : u∈U i) (hj : u∈U j) : i=j := by
    by_contra h
    exact disjoint_left.1 (sep _ _ h) hi hj
  have sum_mem (u : V n) : (∑ i : ↥H,if u∈U i then (1:Nat) else 0) = if mark u then 1 else 0 := by
    by_cases h : mark u
    · obtain ⟨i,hi⟩ := h
      have hh : mark u := ⟨i,hi⟩
      rw [if_pos hh,singleton_sum univ _ (mem_univ i)]
      · simp [hi]
      · intro j _ hne
        have hn : u∉U j := fun h => hne (unique h hi)
        simp [hn]
    · have hn (j : ↥H) : u∉U j := fun hu => h ⟨j,hu⟩
      simp [h,hn]
  unfold fee Zone.tax
  rw [Finset.mul_sum,sum_comm,← sum_add_distrib]
  apply sum_le_sum
  intro e he
  rw [mul_comm 2,← Finset.mul_sum,← mul_add]
  apply Nat.mul_le_mul_left
  have hAdj := (me.mp he).2
  have hCov := (hx.1 _ _ hAdj).2
  by_cases huse : ∃ i : ↥H, (Z i).points e.1 e.2 ∨ (Z i).points e.2 e.1
  · obtain ⟨i,hi⟩ := huse
    have he₁ : e.1∈U i := hi.elim (fun t => t.1) (fun t => Zone.step_end t)
    have he₂ : e.2∈U i := hi.elim (fun t => Zone.step_end t) (fun t => t.1)
    rw [singleton_sum univ _ (mem_univ i)]
    · simp only [Zone.factor,hi,ite_true,add_zero]
      exact hCov
    · intro j _ hne
      have n₁ : e.1∉(Z j).U := fun hp => hne (unique hp he₁)
      have n₂ : e.2∉(Z j).U := fun hp => hne (unique hp he₂)
      simp [Zone.factor,Zone.points,n₁,n₂]
  have hj (i : ↥H) : (Z i).factor e = (if e.1∈U i then 1 else 0)+(if e.2∈U i then 1 else 0) :=
    if_neg (fun h => huse ⟨i,h⟩)
  simp_rw [hj]
  rw [sum_add_distrib,sum_mem,sum_mem]
  have forced (a b : V n) (hAB : G.Adj a b) (ha : mark a)
      (hn : ∀ j : ↥H, ¬(Z j).points a b) (hn' : ∀ j : ↥H, ¬(Z j).points b a) :
      2 ≤ x a b ∧ 1 ≤ x b a := by
    obtain ⟨i,hi⟩ := ha
    have h₁ : 2≤x a b := by
      by_cases he : a=i.val
      · subst a
        have he := hx.2.2 _ (hC (hCH i.property)) _ hAB
        simpa [pins,i.property] using (show 2 ≤ x i.val b from by rw [he]; simp [pins,i.property])
      · have hV := (vp i a hi he).1
        have hne : b≠p i a := fun e => hn i ⟨hi,he,e.symm⟩
        have hh := hx.2.1 _ _ _ hAB hV.1 hne
        rw [hV.2,add_zero] at hh
        exact hh
    refine ⟨h₁,?_⟩
    by_contra! hh
    have hzero : low b a := ⟨hAB.symm,by omega⟩
    have bi : b∈U i := (mU i _).2 (Relation.ReflTransGen.head hzero ((mU i _).1 hi))
    have hne : b≠i.val := fun h => none _ (hCH i.property) _ (h ▸ hzero)
    have hp := fun_low _ _ _ (vp i b bi hne).1 hzero
    exact hn' i ⟨bi,hne,hp⟩
  have fwd (i : ↥H) : ¬(Z i).points e.1 e.2 := fun h => huse ⟨i,Or.inl h⟩
  have bwd (i : ↥H) : ¬(Z i).points e.2 e.1 := fun h => huse ⟨i,Or.inr h⟩
  by_cases h₁ : mark e.1
  · have l := forced e.1 e.2 hAdj h₁ fwd bwd
    by_cases h₂ : mark e.2
    · have r := forced e.2 e.1 hAdj.symm h₂ bwd fwd
      simp only [h₁,h₂,ite_true]
      omega
    · simp only [h₁,h₂,ite_true,ite_false]
      omega
  · by_cases h₂ : mark e.2
    · have r := forced e.2 e.1 hAdj.symm h₂ bwd fwd
      simp only [h₁,h₂,ite_true,ite_false]
      omega
    · simpa [h₁,h₂] using hCov

noncomputable def baseW (G : SimpleGraph (V n)) (w : Edge n → Nat) :=
  2*(∑ e∈edges G,w e)

lemma singleton_le (hn : 3 ≤ n) (hG : G.Connected) {C : Finset (V n)} (hC : C⊆leaves G)
    {i : V n} (hi : i∈C) (w : Edge n → Nat) (F : Zone G C i) :
    price G w 2 (pins C {i}) ≤ baseW G w+F.tax w := by
  classical
  let Z (j : ↥({i} : Finset (V n))) : Zone G C j.val :=
    (mem_singleton.1 j.property).symm ▸ F
  let a : ↥({i}:Finset (V n)) := ⟨i,mem_singleton_self _⟩
  have hs : ∀ j : ↥({i}:Finset (V n)), j=a := fun j => Subtype.ext (mem_singleton.1 j.property)
  have hSep : Separate Z := fun j k h => (h ((hs j).trans (hs k).symm)).elim
  have hP := realize_zones hn hG (singleton_subset_iff.2 hi) hC w Z hSep
  have he : (∑ j : ↥({i} : Finset (V n)),(Z j).tax w) = F.tax w := by
    rw [singleton_sum univ _ (mem_univ a)]
    intro j _ hn
    exact (hn (hs j)).elim
  rw [he] at hP
  exact hP

lemma singleton_opt (hn : 3 ≤ n) (hG : G.Connected) {C : Finset (V n)} (hC : C⊆leaves G)
    {i : V n} (hi : i∈C) (w : Edge n → Nat) :
    ∃ F : Zone G C i, baseW G w+F.tax w=price G w 2 (pins C {i}) ∧
      (∀ u∈F.U, Relation.ReflTransGen F.points u i) := by
  classical
  obtain ⟨x,hx,hX⟩ := attained hn G hG w 2 (pins C {i})
    (by intro v _; by_cases h : v∈({i}:Finset (V n)) <;> by_cases h' : v∈C <;> simp [pins,h,h'])
  obtain ⟨Z,_,hp,hl⟩ := extract_zones (w := w) (singleton_subset_iff.2 hi) hC x hx
  let a : ↥({i}:Finset (V n)) := ⟨i,mem_singleton_self _⟩
  have hs : ∀ j : ↥({i}:Finset (V n)), j=a := fun j => Subtype.ext (mem_singleton.1 j.property)
  rw [singleton_sum univ (fun j => (Z j).tax w) (mem_univ a),hX] at hl
  · exact ⟨Z a,le_antisymm hl (singleton_le hn hG hC hi w (Z a)),hp a⟩
  · intro j _ hn
    exact (hn (hs j)).elim

lemma sum_two {α : Type} [Fintype α] [DecidableEq α] (f : α → Nat) {i j : α} (h : i≠j) :
    (∑ k : α,f k)=f i+f j+∑ k ∈ (univ.erase i).erase j,f k := by
  have hj : j∈(univ : Finset α).erase i := mem_erase.2 ⟨h.symm,mem_univ _⟩
  rw [← add_sum_erase _ f (mem_univ i),← add_sum_erase _ f hj,add_assoc]

lemma merge_optima (hn : 3 ≤ n) (hG : G.Connected) {C H : Finset (V n)}
    (hC : C⊆leaves G) (hH : H⊆C) (w : Edge n → Nat) :
    ∃ F : CoverZones G C H, Separate F ∧
      ∀ i : ↥H, baseW G w+(F i).tax w=price G w 2 (pins C {i.val}) := by
  classical
  let Optimal (F : CoverZones G C H) :=
    ∀ i : ↥H, baseW G w+(F i).tax w=price G w 2 (pins C {i.val}) ∧
      ∀ u∈(F i).U, Relation.ReflTransGen (F i).points u i.val
  let μ (F : CoverZones G C H) := ∑ i : ↥H,(F i).U.card
  have get (i : ↥H) := singleton_opt hn hG hC (hH i.property) w
  choose X hX using get
  have ne : ({s : Nat | ∃ F, Optimal F ∧ μ F=s} : Set Nat).Nonempty := ⟨_,X,hX,rfl⟩
  obtain ⟨F,hF,hMin⟩ := Nat.sInf_mem ne
  refine ⟨F,?_,fun i => (hF i).1⟩
  intro i j hne
  by_contra! he
  obtain ⟨u,hu,hv⟩ := not_disjoint_iff.1 he
  have ij : i.val≠j.val := fun hh => hne (Subtype.ext hh)
  obtain ⟨A,hA,hpA,ca,pathA⟩ := Zone.trim_exists (F i) (F j).U
    (Zone.excluded_root (F j) (hH i.property) ij) (hF i).2
  obtain ⟨B,hB,hpB,cb,pathB⟩ := Zone.trim_exists (F j) (F i).U
    (Zone.excluded_root (F i) (hH j.property) ij.symm) (hF j).2
  have hTax : A.tax w+B.tax w≤(F i).tax w+(F j).tax w := by
    unfold Zone.tax
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro e he
    rw [← mul_add,← mul_add]
    exact Nat.mul_le_mul_left _ (Zone.pair_factor (F i) (F j) A B hA hpA hB hpB ca cb e)
  have hi := singleton_le hn hG hC (hH i.property) w A
  have hj := singleton_le hn hG hC (hH j.property) w B
  have hF₁ := (hF i).1
  have hF₂ := (hF j).1
  have eq₁ : A.tax w = (F i).tax w := by omega
  have eq₂ : B.tax w = (F j).tax w := by omega
  let Y (k : ↥H) : Zone G C k.val :=
    if hh : k=i then hh.symm ▸ A else if hh : k=j then hh.symm ▸ B else F k
  have hYi : Y i=A := by simp [Y]
  have hYj : Y j=B := by simp [Y,hne.symm]
  have hO : Optimal Y := by
    intro a
    by_cases hi : a=i
    · subst a
      rw [hYi,eq₁]
      exact ⟨hF₁,pathA⟩
    · by_cases hj : a=j
      · subst a
        rw [hYj,eq₂]
        exact ⟨hF₂,pathB⟩
      · have he : Y a=F a := by simp [Y,hi,hj]
        rw [he]
        exact hF a
  have hSmall : μ Y < μ F := by
    unfold μ
    rw [sum_two (fun k => (Y k).U.card) hne,sum_two (fun k => (F k).U.card) hne,hYi,hYj]
    have hRest : ∑ k∈((univ : Finset (↥H)).erase i).erase j,(Y k).U.card =
        ∑ k∈((univ : Finset (↥H)).erase i).erase j,(F k).U.card := by
      apply sum_congr rfl
      intro k hk
      obtain ⟨hj,hk⟩ := mem_erase.1 hk
      have hi := (mem_erase.1 hk).1
      simp [Y,hi,hj]
    rw [hRest]
    have hLt : A.U.card<(F i).U.card := by
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.2 ⟨hA.trans Finset.sdiff_subset,?_⟩
      intro he
      have h : u∈A.U := he.symm ▸ hu
      exact (mem_sdiff.1 (hA h)).2 hv
    have hLe := card_le_card (hB.trans Finset.sdiff_subset)
    omega
  have hUp := Nat.sInf_le (s := {s : Nat | ∃ F, Optimal F ∧ μ F=s}) (show μ Y ∈ _ from ⟨Y,hO,rfl⟩)
  rw [← hMin] at hUp
  omega

lemma double_price (hn : 3 ≤ n) (hG : G.Connected) {C H : Finset (V n)}
    (hC : C⊆leaves G) (hH : H⊆C) (w : Edge n → Nat) :
    price G w 2 (pins C H) = baseW G w + ∑ i : ↥H,(price G w 2 (pins C {i.val})-baseW G w) := by
  classical
  obtain ⟨F,hSep,hF⟩ := merge_optima hn hG hC hH w
  have hVal (i : ↥H) : price G w 2 (pins C {i.val})-baseW G w=(F i).tax w := by rw [← hF i]; omega
  simp_rw [hVal]
  apply le_antisymm (realize_zones hn hG hH hC w F hSep)
  obtain ⟨x,hx,hX⟩ := attained hn G hG w 2 (pins C H)
    (by intro i _; by_cases h : i∈H <;> by_cases h' : i∈C <;> simp [pins,h,h'])
  obtain ⟨Z,_,_,hZ⟩ := extract_zones hH hC x hx (w := w)
  rw [hX] at hZ
  apply le_trans _ hZ
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i _
  have hi := singleton_le hn hG hC (hH i.property) w (Z i)
  rw [← hF i] at hi
  omega

end Doubled

lemma price_congr {G : SimpleGraph (V n)} {w : Edge n → Nat} (q : Nat)
    {h h' : V n → Nat} (he : ∀ i∈leaves G,h i=h' i) :
    price G w q h=price G w q h' := by
  unfold price
  congr 1
  ext p
  constructor <;> rintro ⟨x,hx,hh⟩
  · exact ⟨x,⟨hx.1,hx.2.1,fun i hi j hij => (hx.2.2 i hi j hij).trans (he i hi)⟩,hh⟩
  · exact ⟨x,⟨hx.1,hx.2.1,fun i hi j hij => (hx.2.2 i hi j hij).trans (he i hi).symm⟩,hh⟩

lemma base_eq (hn : 3 ≤ n) {G : SimpleGraph (V n)} (hG : G.Connected) (w : Edge n → Nat) :
    price G w 2 (fun _ => 0) = baseW G w := by
  have he := double_price hn hG (empty_subset (leaves G)) (empty_subset (∅ : Finset (V n))) w
  rw [show pins ∅ ∅ = (fun _ : V n => 0) by funext i; simp [pins]] at he
  simpa using he

noncomputable def posSet (G : SimpleGraph (V n)) (h : V n → Nat) (t : Nat) :=
  (leaves G).filter (fun i => t < h i)

noncomputable def highSet (G : SimpleGraph (V n)) (h : V n → Nat) (q t : Nat) :=
  (leaves G).filter (fun i => q-t ≤ h i)

def probePin (i : V n) (S : Finset (V n)) (j : V n) :=
  if j=i then 2 else if j∈S then 1 else 0

lemma layer_eq (hn : 3 ≤ n) {G : SimpleGraph (V n)} (hG : G.Connected)
    (w : Edge n → Nat) (q t : Nat) (h : V n → Nat) (ht : t < q/2) :
    price G w 2 (fun i => layer q t (h i)) =
      baseW G w + ∑ i∈highSet G h q t, (price G w 2 (probePin i ((posSet G h t).erase i))-baseW G w) := by
  classical
  let C := posSet G h t
  let H := highSet G h q t
  have mh (i : V n) : i∈H ↔ i∈leaves G ∧ q-t≤h i := by simp [H,highSet]
  have mc (i : V n) : i∈C ↔ i∈leaves G ∧ t<h i := by simp [C,posSet]
  have hs : H⊆C := fun i hi => (mc i).2 ⟨((mh i).1 hi).1,by have := ((mh i).1 hi).2; omega⟩
  have h0 : price G w 2 (fun i => layer q t (h i))=price G w 2 (pins C H) := by
    apply price_congr
    intro i hi
    have he : q≤t+h i ↔ q-t≤h i := by omega
    simp only [layer,pins,mh,mc,hi,true_and,he]
    by_cases ha : q-t≤h i
    · have hb : t<h i := by omega
      simp [ha,hb]
    · simp only [ha,ite_false,add_zero]
  rw [h0,double_price hn hG (fun i hi => ((mc i).1 hi).1) hs w]
  congr 1
  rw [← Finset.sum_attach (s := H)]
  apply sum_congr rfl
  intro i hi
  congr 1
  apply price_congr
  intro j hj
  by_cases he : j=i.val <;> simp [pins,probePin,he,C]

end PEqualNP.Outside.L_lib_25662_aux

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_25662 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat), 3 ≤ n → ∀ (G : SimpleGraph (Fin n)), G.Connected →
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)
  let degree := fun u : Fin n => (Finset.univ.filter (fun v => G.Adj u v)).card
  let L := Finset.univ.filter (fun u => degree u = 1)
  ∀ (w : Fin n × Fin n → Nat), (∀ e ∈ E, 0 < w e) →
    let W := ∑ e ∈ E, w e
    let legal := fun (q : Nat) (h : Fin n → Nat) (x : Fin n → Fin n → Nat) =>
      (∀ u v, G.Adj u v → x u v ≤ q ∧ q ≤ x u v + x v u) ∧
      (∀ u v z, G.Adj u v → G.Adj u z → v ≠ z → q ≤ x u v + x u z) ∧
      ∀ i ∈ L, ∀ j, G.Adj i j → x i j = h i
    let fee := fun (x : Fin n → Fin n → Nat) => ∑ e ∈ E, w e * (x e.1 e.2 + x e.2 e.1)
    let price := fun q h => sInf {P : Nat | ∃ x, legal q h x ∧ fee x = P}
    let bin := fun (S : Finset (Fin n)) => price 1 (fun i => if i ∈ S then 1 else 0)
    let base := price 2 (fun _ => 0)
    let probe := fun (i : Fin n) (S : Finset (Fin n)) =>
      price 2 (fun j => if j = i then 2 else if j ∈ S then 1 else 0) - base
    let bonus := fun (i j : Fin n) => bin {i,j} + bin ∅ - (bin {i} + bin {j})
    ∀ (q : Nat) (h : Fin n → Nat), (∀ i ∈ L, h i ≤ q) →
      let pos := fun t : Nat => L.filter (fun i => t < h i)
      let high := fun t : Nat => L.filter (fun i => q-t ≤ h i)
      let mid := pos (q/2)
      let binary := bin ∅ + ∑ i ∈ mid,
        ((bin {i} - bin ∅) + (mid.filter (fun j => j < i)).sup (fun j => bonus i j))
      let layers := ∑ t ∈ Finset.range (q/2), ∑ i ∈ high t, probe i ((pos t).erase i)
      base = 2*W ∧ price q h = (q/2)*base + layers + (q % 2)*binary := by
  intro n hn G hG E degree L w hw W legal fee price bin base probe bonus q h hh pos high mid binary layers
  classical
  have hE : E = L_lib_25662_aux.edges G := by
    ext e
    refine Iff.trans (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ e) ?_
    exact ⟨fun h => L_lib_25662_aux.me.2 h.2,fun h => ⟨Finset.mem_univ _,L_lib_25662_aux.me.1 h⟩⟩
  have hL : L = L_lib_25662_aux.leaves G := by
    ext i
    refine Iff.trans (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ i) ?_
    exact ⟨fun h => L_lib_25662_aux.ml.2 h.2,fun h => ⟨Finset.mem_univ _,L_lib_25662_aux.ml.1 h⟩⟩
  have hFee (x : Fin n → Fin n → Nat) : fee x = L_lib_25662_aux.fee (L_lib_25662_aux.edges G) w x := by
    change (∑ e∈E,w e*(x e.1 e.2+x e.2 e.1)) = _
    rw [hE]
    rfl
  have hLegal (r : Nat) (a : Fin n → Nat) (x : Fin n → Fin n → Nat) :
      legal r a x ↔ L_lib_25662_aux.Legal G r a x := by
    change (_ ∧ _ ∧ ∀ i∈L, ∀ j,G.Adj i j → x i j=a i) ↔ _
    rw [hL]
    rfl
  have hPrice (r : Nat) (a : Fin n → Nat) : price r a=L_lib_25662_aux.price G w r a := by
    change sInf {p : Nat | ∃ x,legal r a x ∧ fee x=p} = _
    unfold L_lib_25662_aux.price
    apply congrArg sInf
    ext p
    exact exists_congr (fun x => and_congr (hLegal _ _ _) (by rw [hFee]))
  have base_iff : base=L_lib_25662_aux.baseW G w :=
    (hPrice 2 _).trans (L_lib_25662_aux.base_eq hn hG w)
  have hBin (S : Finset (Fin n)) : bin S=L_lib_25662_aux.bin G w S := by
    change price 1 _ = _
    rw [hPrice]
    unfold L_lib_25662_aux.bin
    congr 1
  have hBonus (i j : Fin n) : bonus i j=L_lib_25662_aux.pairBonus G w i j := by
    unfold bonus L_lib_25662_aux.pairBonus
    simp_rw [hBin]
    congr 3
    ext k
    simp
  have hPos (t : Nat) : pos t=L_lib_25662_aux.posSet G h t := by
    ext i
    refine (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ i).trans ?_
    simp [L_lib_25662_aux.posSet,hL]
  have hHigh (t : Nat) : high t=L_lib_25662_aux.highSet G h q t := by
    ext i
    refine (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ i).trans ?_
    simp [L_lib_25662_aux.highSet,hL]
  have hProbe (i : Fin n) (S : Finset (Fin n)) :
      probe i S=L_lib_25662_aux.price G w 2 (L_lib_25662_aux.probePin i S)-L_lib_25662_aux.baseW G w := by
    change price 2 _-base=_
    rw [hPrice,base_iff]
    congr 1
    congr 1
    funext j
    by_cases he : j=i <;> by_cases hS : j∈S <;> simp [L_lib_25662_aux.probePin,he,hS]
  have hMid : mid ⊆ L_lib_25662_aux.leaves G := by
    change pos (q/2)⊆_
    rw [hPos]
    exact Finset.filter_subset _ _
  have hp (i : Fin n) (hi : i∈L_lib_25662_aux.leaves G) :
      L_lib_25662_aux.middle q (h i)=L_lib_25662_aux.pin mid i := by
    have hMe : i∈mid ↔ q/2 < h i := by
      change i∈pos (q/2) ↔ _
      rw [hPos]
      simp [L_lib_25662_aux.posSet,hi]
    unfold L_lib_25662_aux.middle L_lib_25662_aux.pin
    by_cases ht : q/2 < h i
    · simp [ht,hMe.2 ht]
    · simp [ht,show i∉mid from fun h => ht (hMe.1 h)]
  have hBinary : L_lib_25662_aux.price G w 1 (fun i => L_lib_25662_aux.middle q (h i)) = binary := by
    rw [L_lib_25662_aux.price_congr 1 hp]
    change L_lib_25662_aux.bin G w mid = _
    rw [L_lib_25662_aux.binary_price hn hG (fun e he => hw e (hE.symm ▸ he)) hMid]
    change _ = bin ∅ + ∑ i∈mid,
      ((bin {i}-bin ∅) +
        (@Finset.filter _ (fun j => j < i) (fun _ => Classical.propDecidable _) mid).sup (fun j => bonus i j))
    simp_rw [hBin,hBonus]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    congr 1
    ext j
    simp
  have hDecomp := L_lib_25662_aux.decomposition hn G hG w q h (fun i hi => hh i (hL.symm ▸ hi))
  have hLayer (t : Nat) (ht : t ∈ Finset.range (q/2)) :
      L_lib_25662_aux.price G w 2 (fun i => L_lib_25662_aux.layer q t (h i)) =
        base+∑ i∈high t, probe i ((pos t).erase i) := by
    rw [L_lib_25662_aux.layer_eq hn hG w q t h (Finset.mem_range.1 ht),base_iff,hHigh]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hProbe]
    congr 1
    congr 1
    funext j
    have he : i = j ↔ j = i := eq_comm
    by_cases hj : j=i
    · simp [L_lib_25662_aux.probePin,hj]
    · simp [L_lib_25662_aux.probePin,hj,he,hPos]
  constructor
  · rw [base_iff]
    change 2*(∑ e∈L_lib_25662_aux.edges G,w e)=2*(∑ e∈E,w e)
    rw [hE]
  · rw [hPrice,hDecomp,hBinary,Finset.sum_congr rfl hLayer,Finset.sum_add_distrib,
      Finset.sum_const_nat (fun _ _ => rfl),Finset.card_range]
    have hlayers : (∑ t∈Finset.range (q/2), ∑ i∈high t, probe i ((pos t).erase i))=layers := by
      unfold layers
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      ext j
      constructor <;> intro hh
      · obtain ⟨hn,hm⟩ := Finset.mem_erase.1 hh
        exact (@Finset.mem_erase _ (fun _ _ => Classical.propDecidable _) _ _ _).2 ⟨hn,hm⟩
      · obtain ⟨hn,hm⟩ := (@Finset.mem_erase _ (fun _ _ => Classical.propDecidable _) _ _ _).1 hh
        exact Finset.mem_erase.2 ⟨hn,hm⟩
    rw [hlayers]
