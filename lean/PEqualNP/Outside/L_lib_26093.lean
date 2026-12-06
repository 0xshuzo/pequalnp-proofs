import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26093_aux

open Finset

def Uses (Cl : List (List ℕ)) (c : ℕ) : Finset ℕ :=
  (range (Cl.getD c []).length).image (fun p => (Cl.getD c []).getD p 0 / 2)

def Good (Cl : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (Cl.getD c []).length ∧ ∃ q : ℕ, q < (Cl.getD c []).length ∧
    (A ((Cl.getD c []).getD p 0 / 2) != ((Cl.getD c []).getD p 0 % 2 == 1)) ≠
    (A ((Cl.getD c []).getD q 0 / 2) != ((Cl.getD c []).getD q 0 % 2 == 1))

def Strict (Cl : List (List ℕ)) (C : Finset ℕ) : Prop :=
  ∀ S : Finset ℕ, S ⊆ C → S.Nonempty → S.card < (S.biUnion (Uses Cl)).card

lemma union_delete_pair (Cl : List (List ℕ)) (f : ℕ → ℕ) (S : Finset ℕ) :
    S.biUnion (fun c => (Uses Cl c).image f) = (S.biUnion (Uses Cl)).image f := by
  ext u
  simp only [mem_biUnion, mem_image]
  constructor
  · rintro ⟨c,hc,v,hv,rfl⟩
    exact ⟨v,⟨c,hc,hv⟩,rfl⟩
  · rintro ⟨v,⟨c,hc,hv⟩,rfl⟩
    exact ⟨c,hc,v,hv,rfl⟩

lemma card_image_loss (U : Finset ℕ) (x y : ℕ)
    (f : ℕ → ℕ) (hf : ∀ v, f v = if v = y then x else v) :
    U.card ≤ (U.image f).card + 1 := by
  classical
  have hs : U.erase y ⊆ U.image f := by
    intro z hz
    obtain ⟨hne,hmem⟩ := mem_erase.mp hz
    exact mem_image.mpr ⟨z,hmem,by simp [hf,hne]⟩
  have hu : U ⊆ insert y (U.image f) := by
    intro z hz
    by_cases h : z = y
    · simp [h]
    · exact mem_insert_of_mem (hs (mem_erase.mpr ⟨h,hz⟩))
  have a := card_le_card hu
  exact a.trans (card_insert_le _ _)

def val (code : ℕ) : ℕ := code / 2
def sign (code : ℕ) : Bool := code % 2 == 1

def substitute (x y : ℕ) (flip : Bool) (code : ℕ) : ℕ :=
  if val code = y then 2*x + (if sign code != flip then 1 else 0) else code

lemma val_encode (x : ℕ) (b : Bool) : val (2*x+(if b then 1 else 0))=x := by
  cases b <;> simp only [val, Bool.false_eq_true, ite_false, ite_true] <;> omega

lemma sign_encode (x : ℕ) (b : Bool) : sign (2*x+(if b then 1 else 0))=b := by
  have h₁ : (2*x+1)%2=1 := by omega
  cases b <;> simp [sign,h₁]

lemma substitute_var (x y : ℕ) (flip : Bool) (code : ℕ) :
    val (substitute x y flip code) = if val code = y then x else val code := by
  by_cases h : val code = y
  · simp only [substitute,ite_eq_left h,val_encode]
  · simp [substitute,h]

lemma substitute_eval (x y : ℕ) (flip : Bool) (A : ℕ → Bool) (code : ℕ) :
    (A (val (substitute x y flip code)) != sign (substitute x y flip code)) =
    ((if val code = y then A x != flip else A (val code)) != sign code) := by
  by_cases h : val code = y
  · simp only [substitute,ite_eq_left h,val_encode,sign_encode]
    cases A x <;> cases flip <;> cases sign code <;> rfl
  · simp only [substitute,ite_eq_right h]

def substList (Cl : List (List ℕ)) (x y : ℕ) (flip : Bool) : List (List ℕ) :=
  Cl.map (fun C => C.map (substitute x y flip))

lemma list_get (Cl : List (List ℕ)) (x y c : ℕ) (flip : Bool) :
    ((substList Cl x y flip).getD c []) = (Cl.getD c []).map (substitute x y flip) := by
  simp only [substList,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases Cl[c]? <;> rfl

lemma use_subst (Cl : List (List ℕ)) (x y c : ℕ) (flip : Bool) :
    Uses (substList Cl x y flip) c =
      (Uses Cl c).image (fun v => if v = y then x else v) := by
  classical
  rw [Uses,list_get,List.length_map,Uses,Finset.image_image]
  apply Finset.image_congr
  intro p hp
  have h := mem_range.mp hp
  have h' : p < ((Cl.getD c []).map (substitute x y flip)).length := by simpa using h
  change ((Cl.getD c []).map (substitute x y flip)).getD p 0 / 2 =
    if (Cl.getD c []).getD p 0 / 2 = y then x else (Cl.getD c []).getD p 0 / 2
  rw [List.getD_eq_getElem _ _ h',List.getElem_map,List.getD_eq_getElem _ _ h]
  exact substitute_var x y flip _

lemma keep_good (Cl : List (List ℕ)) (x y c : ℕ) (flip : Bool) (A : ℕ → Bool)
    (h : Good (substList Cl x y flip) A c) :
    Good Cl (fun v => if v = y then A x != flip else A v) c := by
  obtain ⟨p,hp,q,hq,hne⟩ := h
  rw [list_get,List.length_map] at hp hq
  refine ⟨p,hp,q,hq,?_⟩
  rw [list_get] at hne
  have eq (i : ℕ) (hi : i < (Cl.getD c []).length) :
      (((Cl.getD c []).map (substitute x y flip)).getD i 0) =
        substitute x y flip ((Cl.getD c []).getD i 0) := by
    have h' : i < ((Cl.getD c []).map (substitute x y flip)).length := by simpa using hi
    rw [List.getD_eq_getElem _ _ h',List.getElem_map,List.getD_eq_getElem _ _ hi]
  rw [eq p hp,eq q hq] at hne
  change (A (val (substitute x y flip _)) != sign (substitute x y flip _)) ≠
    (A (val (substitute x y flip _)) != sign (substitute x y flip _)) at hne
  rw [substitute_eval,substitute_eval] at hne
  exact hne

lemma has_pair (Cl : List (List ℕ)) (C : Finset ℕ) (hC : Strict Cl C)
    (hNE : C.Nonempty) :
    ∃ c ∈ C, ∃ x ∈ Uses Cl c, ∃ y ∈ Uses Cl c, x ≠ y ∧
      Strict (substList Cl x y false) (C.erase c) := by
  classical
  let Tight (S : Finset ℕ) := S ⊆ C ∧ S.Nonempty ∧ (S.biUnion (Uses Cl)).card = S.card + 1
  by_cases hex : ∃ S, Tight S ∧ S ≠ C
  · let family := C.powerset.filter (fun S => Tight S ∧ S ≠ C)
    have hfam : family.Nonempty := by
      obtain ⟨S,hS,hn⟩ := hex
      exact ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hS.1, hS,hn⟩⟩
    obtain ⟨B,hB,hmin⟩ := Finset.exists_min_image family Finset.card hfam
    obtain ⟨hsub,(hBt : Tight B),hne⟩ := mem_filter.mp hB
    obtain ⟨c,hc⟩ := hBt.2.1
    have hct : 1 < (Uses Cl c).card := by
      have h := hC {c} (singleton_subset_iff.mpr (hBt.1 hc)) (singleton_nonempty c)
      simpa using h
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hct
    refine ⟨c,hBt.1 hc,x,hx,y,hy,hxy,?_⟩
    intro S hS hSn
    let U := S.biUnion (Uses Cl)
    let f (v : ℕ) := if v = y then x else v
    have e : S.biUnion (Uses (substList Cl x y false)) = U.image f := by
      calc
        _ = S.biUnion (fun c => (Uses Cl c).image f) := by
          congr 1
          funext c
          exact use_subst Cl x y c false
        _ = _ := union_delete_pair Cl f S
    rw [e]
    have loss := card_image_loss U x y f (fun _ => rfl)
    have hS' := hS.trans (erase_subset c C)
    have hstrict : S.card < U.card := hC S hS' hSn
    by_contra! hfail
    have hEq : U.card = S.card + 1 := by omega
    have hx' : x∈U := by
      by_contra hn
      have inj : Set.InjOn f (↑U : Set ℕ) := by
        intro a ha b hb hh
        by_cases h₁ : a=y <;> by_cases h₂ : b=y <;> simp_all [f]
      have z := card_image_iff.mpr inj
      omega
    have hy' : y∈U := by
      by_contra hn
      have eq : U.image f = U := by
        ext v
        simp only [mem_image]
        constructor
        · rintro ⟨u,hu,rfl⟩
          simpa [f,ne_of_mem_of_not_mem hu hn] using hu
        · intro hu
          exact ⟨v,hu,by simp [f,ne_of_mem_of_not_mem hu hn]⟩
      rw [eq] at hfail
      omega
    let V := B.biUnion (Uses Cl)
    have hIV : (U ∩ V).card ≥ 2 := by
      have hxV : x∈V := mem_biUnion.mpr ⟨c,hc,hx⟩
      have hyV : y∈V := mem_biUnion.mpr ⟨c,hc,hy⟩
      exact one_lt_card.mpr ⟨x,mem_inter.mpr ⟨hx',hxV⟩,y,mem_inter.mpr ⟨hy',hyV⟩,hxy⟩
    have hUn : (S ∪ B).Nonempty := hSn.mono subset_union_left
    have hU := hC (S ∪ B) (union_subset hS' hBt.1) hUn
    have eU : (S ∪ B).biUnion (Uses Cl) = U ∪ V := by
      ext a
      simp only [mem_biUnion,mem_union,U,V]
      constructor
      · rintro ⟨d,hdS|hdB,hda⟩
        · exact Or.inl ⟨d,hdS,hda⟩
        · exact Or.inr ⟨d,hdB,hda⟩
      · rintro (⟨d,hdS,hda⟩|⟨d,hdB,hda⟩)
        · exact ⟨d,Or.inl hdS,hda⟩
        · exact ⟨d,Or.inr hdB,hda⟩
    rw [eU] at hU
    have hv : V.card = B.card + 1 := hBt.2.2
    have ha := card_union_add_card_inter S B
    have hb := card_union_add_card_inter U V
    have hN : (S ∩ B).Nonempty := by
      rw [← card_pos]
      omega
    have hvar : (S ∩ B).biUnion (Uses Cl) ⊆ U ∩ V := by
      intro i hi
      obtain ⟨d,hd,hi⟩ := mem_biUnion.mp hi
      obtain ⟨hdS,hdB⟩ := mem_inter.mp hd
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨d,hdS,hi⟩,mem_biUnion.mpr ⟨d,hdB,hi⟩⟩
    have hb' := card_le_card hvar
    have hisub : S ∩ B ⊆ C := inter_subset_right.trans hBt.1
    have hut := hC (S∩B) hisub hN
    have hit : ((S∩B).biUnion (Uses Cl)).card = (S∩B).card + 1 := by omega
    have hlt : (S ∩ B).card < B.card := by
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right,?_⟩
      intro he
      have hh : c∈S:= (mem_inter.mp (he.symm ▸ hc)).1
      exact (mem_erase.mp (hS hh)).1 rfl
    have hin : S∩B∈family := by
      refine mem_filter.mpr ⟨mem_powerset.mpr hisub,⟨hisub,hN,hit⟩,?_⟩
      intro he
      exact hne (Subset.antisymm hBt.1 (he ▸ inter_subset_right))
    exact (not_lt_of_ge (hmin _ hin)) hlt
  · obtain ⟨c,hc⟩ := hNE
    have hct : 1 < (Uses Cl c).card := by
      simpa using hC {c} (singleton_subset_iff.mpr hc) (singleton_nonempty c)
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hct
    refine ⟨c,hc,x,hx,y,hy,hxy,?_⟩
    intro S hS hSn
    let U := S.biUnion (Uses Cl)
    let f (v : ℕ) := if v = y then x else v
    have e : S.biUnion (Uses (substList Cl x y false)) = U.image f := by
      calc
        _ = S.biUnion (fun c => (Uses Cl c).image f) := by
          congr 1
          funext c
          exact use_subst Cl x y c false
        _ = _ := union_delete_pair Cl f S
    rw [e]
    have loss := card_image_loss U x y f (fun _ => rfl)
    have hS' := hS.trans (erase_subset c C)
    have hstrict : S.card < U.card := hC S hS' hSn
    have hp : S ≠ C := fun he => (mem_erase.mp (hS (he.symm ▸ hc))).1 rfl
    have ht : ¬ U.card = S.card + 1 := fun he => hex ⟨S,⟨hS',hSn,he⟩,hp⟩
    omega

lemma solve (Cl : List (List ℕ)) (C : Finset ℕ) (hC : Strict Cl C) :
    ∃ A : ℕ → Bool, ∀ c ∈ C, Good Cl A c := by
  classical
  induction h : C.card using Nat.strong_induction_on generalizing Cl C with
  | ind m ih =>
    by_cases hNE : C.Nonempty
    · obtain ⟨c,hc,x,hx,y,hy,hxy,ht⟩ := has_pair Cl C hC hNE
      obtain ⟨p,hp,hpx⟩ := mem_image.mp hx
      obtain ⟨q,hq,hqy⟩ := mem_image.mp hy
      let flip := sign ((Cl.getD c []).getD p 0) == sign ((Cl.getD c []).getD q 0)
      have he : Strict (substList Cl x y flip) (C.erase c) := by
        intro S hS hSN
        have eq : Uses (substList Cl x y flip) = Uses (substList Cl x y false) := by
          funext j
          rw [use_subst,use_subst]
        rw [eq]
        exact ht S hS hSN
      have hlt : (C.erase c).card < m := by
        have hpos : 0 < C.card := card_pos.mpr hNE
        rw [card_erase_of_mem hc]
        omega
      obtain ⟨A,hA⟩ := ih _ hlt (substList Cl x y flip) (C.erase c) he rfl
      let B (v : ℕ) := if v = y then A x != flip else A v
      refine ⟨B,fun d hd => ?_⟩
      by_cases hdc : d=c
      · subst d
        refine ⟨p,mem_range.mp hp,q,mem_range.mp hq,?_⟩
        simp only [hpx,hqy,B,ite_eq_right hxy,ite_eq_left rfl]
        change (A x != sign ((Cl.getD c []).getD p 0)) ≠
          ((A x != flip) != sign ((Cl.getD c []).getD q 0))
        unfold flip
        cases A x <;> cases sign ((Cl.getD c []).getD p 0) <;>
          cases sign ((Cl.getD c []).getD q 0) <;> decide
      · exact keep_good Cl x y d flip A (hA d (mem_erase.mpr ⟨hdc,hd⟩))
    · exact ⟨fun _ => false,fun c hc => (hNE ⟨c,hc⟩).elim⟩

end PEqualNP.Outside.L_lib_26093_aux

open PEqualNP.Outside.L_lib_26093_aux in
theorem PEqualNP.Outside.L_lib_26093 :
    ∀ (Cl : List (List ℕ)),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  let vars : Finset ℕ → Finset ℕ := fun S => S.biUnion (fun c => (Finset.range (len c)).image (fun p => lit c p / 2))
  (∀ S : Finset ℕ, S ⊆ Finset.range m → S.Nonempty → S.card < (vars S).card) →
  ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c := by
  intro Cl m len lit nae vars h
  obtain ⟨A,hA⟩ := solve Cl (Finset.range m) h
  exact ⟨A,fun c hc => hA c (Finset.mem_range.mpr hc)⟩
