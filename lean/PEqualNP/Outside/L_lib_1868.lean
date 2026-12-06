import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1868_aux

open Finset SimpleGraph
open scoped Classical

def bip {A B : Type} (E : Finset (A × B)) : SimpleGraph (A ⊕ B) where
  Adj
    | .inl a, .inr b => (a,b) ∈ E
    | .inr b, .inl a => (a,b) ∈ E
    | _, _ => False
  symm := by constructor; rintro (a|a) (b|b) h <;> exact h
  loopless := by constructor; rintro (a|a) h <;> exact h

def spoke {A B : Type} : A × B ↪ Sym2 (A ⊕ B) where
  toFun e := s(Sum.inl e.1,Sum.inr e.2)
  inj' := by
    intro e f h
    rcases Sym2.eq_iff.mp h with ⟨ha,hb⟩ | ⟨ha,_⟩
    · exact Prod.ext (Sum.inl.inj ha) (Sum.inr.inj hb)
    · cases ha

theorem spoke_val {A B : Type} (x : A×B) : spoke x = s(Sum.inl x.1,Sum.inr x.2) := rfl

theorem bip_edgeSet {A B : Type} (E : Finset (A × B)) :
    (bip E).edgeSet = (E.map spoke : Set (Sym2 (A ⊕ B))) := by
  rw [Set.ext_iff,Sym2.forall]
  rintro (a|a) (b|b)
  all_goals
    rw [SimpleGraph.mem_edgeSet,Finset.mem_coe,mem_map]
    simp only [bip,spoke_val,Sym2.eq_iff,
      Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,false_and,and_false,or_false,false_or]
    first
    | exact ⟨fun h => ⟨_,h,rfl,rfl⟩,by rintro ⟨⟨a,b⟩,he,rfl,rfl⟩; exact he⟩
    | simp

theorem bip_ncard {A B : Type} (E : Finset (A × B)) : (bip E).edgeSet.ncard = E.card := by
  rw [bip_edgeSet,Set.ncard_coe_finset,card_map]

theorem bip_le {A B : Type} {E F : Finset (A × B)} (h : E ⊆ F) : bip E ≤ bip F := by
  rintro (a|a) (b|b) ha
  · exact ha.elim
  · exact h ha
  · exact h ha
  · exact ha.elim

theorem get_neighbors {A B : Type} {E : Finset (A×B)} (d : (bip E).Dart) :
    (∃ a b, d.fst = .inl a ∧ d.snd = .inr b ∧ (a,b)∈E) ∨
    (∃ a b, d.snd = .inl a ∧ d.fst = .inr b ∧ (a,b)∈E) := by
  have h := d.adj
  rcases h₁ : d.fst with a|b <;> rcases h₂ : d.snd with c|d'
  · simp [h₁,h₂,bip] at h
  · exact Or.inl ⟨a,d',rfl,rfl,by simpa [h₁,h₂,bip] using h⟩
  · exact Or.inr ⟨c,b,rfl,rfl,by simpa [h₁,h₂,bip] using h⟩
  · simp [h₁,h₂,bip] at h

theorem nolap {A B : Type} (L : List A) (f : A→B) (h : (L.map f).Nodup) :
    ∀ a ∈ L, ∀ b ∈ L, f a=f b → a=b := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons,List.nodup_cons] at h
    intro a ha b hb he
    rcases List.mem_cons.mp ha with ea|ha' <;> rcases List.mem_cons.mp hb with eb|hb'
    · exact ea.trans eb.symm
    · exact False.elim (h.1 (List.mem_map.mpr ⟨b,hb',he.symm.trans (congrArg f ea)⟩))
    · exact False.elim (h.1 (List.mem_map.mpr ⟨a,ha',he.trans (congrArg f eb)⟩))
    · exact ih h.2 a ha' b hb' he

theorem via_relation {A B : Type} (R : A → B → Prop)
    (hA : ∀ a, ∃ b, R a b) (hB : ∀ b, ∃ a, R a b)
    (uniq : ∀ a b c, R a b → R a c → b=c)
    (uniq' : ∀ a b c, R a c → R b c → a=b) :
    ∃ e : A ≃ B, ∀ a, R a (e a) := by
  choose f hf using hA
  have inj : Function.Injective f := fun a b e => uniq' a b (f b) (e ▸ hf a) (hf b)
  have sur : Function.Surjective f := by
    intro b
    obtain ⟨a,ha⟩ := hB b
    exact ⟨a,uniq a _ b (hf a) ha⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,hf⟩

noncomputable def expand {A : Type} {L R : Set A} (e : L ≃ R) (h : (Lᶜ : Set A) ≃ (Rᶜ : Set A)) :
    Equiv.Perm A := by
  classical
  exact (Equiv.Set.sumCompl L).symm.trans ((Equiv.sumCongr e h).trans (Equiv.Set.sumCompl R))

theorem expand_on {A : Type} {L R : Set A} (e : L ≃ R) ( h : (Lᶜ : Set A) ≃ (Rᶜ : Set A))
    (a : L) : expand e h a.val = (e a).val := by
  classical simp [expand,Equiv.Set.sumCompl_symm_apply]

theorem expand_off {A : Type} {L R : Set A} (e : L ≃ R) ( h : (Lᶜ : Set A) ≃ (Rᶜ : Set A))
    (a : (Lᶜ : Set A)) : expand e h a.val = (h a).val := by
  classical simp [expand,Equiv.Set.sumCompl_symm_apply_compl]

variable {m : ℕ}
abbrev Cell (m : ℕ) := Fin m × Fin m
abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)

def switch (P : Finset (Cell m)) : Prop :=
  ∃ f g : Perm m, f≠g ∧ ∀ i, f i ≠ g i → (i,f i)∈P ∧ (i,g i)∈P

theorem switch_of_cycle (E : Finset (Cell m)) {u : Fin m ⊕ Fin m} (p : (bip E).Walk u u)
    (hp : p.IsCycle) : switch E := by
  classical
  let D := p.darts
  have hF : (D.map (·.fst)).Nodup := by
    simpa only [D,Walk.map_fst_darts] using hp.nodup_dropLast_support
  have hT : (D.map (·.snd)).Nodup := by simpa only [D,Walk.map_snd_darts] using hp.support_nodup
  have hE : (D.map Dart.edge).Nodup := by simpa only [D,← Walk.edges_eq_map_darts] using hp.edges_nodup
  have matchV (x : Fin m ⊕ Fin m) :
      (∃ d ∈ D, d.fst=x) ↔ (∃ d ∈ D,d.snd=x) := by
    rw [← List.mem_map,← List.mem_map]
    simpa only [D,Walk.map_fst_darts,Walk.map_snd_darts] using (p.tail_support_perm_dropLast_support.symm.mem_iff (a := x))
  let L : Set (Fin m) := {i | ∃ d ∈ D,d.fst = Sum.inl i}
  let R : Set (Fin m) := {i | ∃ d ∈ D,d.fst = Sum.inr i}
  let F (a : L) (b : R) := ∃ d ∈ D,d.fst = Sum.inl a.val ∧ d.snd = Sum.inr b.val
  let B (a : L) (b : R) := ∃ d ∈ D,d.snd = Sum.inl a.val ∧ d.fst = Sum.inr b.val
  have useLeft (a : L) : ∃ b : R,F a b := by
    obtain ⟨d,hd,ha⟩ := a.property
    rcases get_neighbors d with ⟨i,j,hi,hj,_⟩ | ⟨i,j,_,hj,_⟩
    · exact ⟨⟨j,(matchV _).2 ⟨d,hd,hj⟩⟩,d,hd,ha,hj⟩
    · rw [ha] at hj
      cases hj
  have useRight (b : R) : ∃ a : L,F a b := by
    obtain ⟨d,hd,hb⟩ := (matchV _).1 b.property
    rcases get_neighbors d with ⟨i,j,hi,hj,_⟩ | ⟨i,j,hi,_,_⟩
    · exact ⟨⟨i,⟨d,hd,hi⟩⟩,d,hd,hi,hb⟩
    · rw [hb] at hi
      cases hi
  have useLeft' (a : L) : ∃ b : R,B a b := by
    obtain ⟨d,hd,ha⟩ := (matchV _).1 a.property
    rcases get_neighbors d with ⟨i,j,_,hj,_⟩ | ⟨i,j,hi,hj,_⟩
    · rw [ha] at hj
      cases hj
    · exact ⟨⟨j,⟨d,hd,hj⟩⟩,d,hd,ha,hj⟩
  have useRight' (b : R) : ∃ a : L,B a b := by
    obtain ⟨d,hd,hb⟩ := b.property
    rcases get_neighbors d with ⟨i,j,hi,_,_⟩ | ⟨i,j,hi,hj,_⟩
    · rw [hb] at hi
      cases hi
    · exact ⟨⟨i,(matchV _).2 ⟨d,hd,hi⟩⟩,d,hd,hi,hb⟩
  obtain ⟨f,hf⟩ := via_relation F useLeft useRight
    (by
      rintro a b c ⟨d,hd,hda,hdb⟩ ⟨e,he,hea,hec⟩
      have hh := nolap D (·.fst) hF d hd e he (hda.trans hea.symm)
      exact Subtype.ext (Sum.inr.inj (hdb.symm.trans (hh ▸ hec))))
    (by
      rintro a b c ⟨d,hd,hda,hdc⟩ ⟨e,he,heb,hec⟩
      have hh := nolap D (·.snd) hT d hd e he (hdc.trans hec.symm)
      exact Subtype.ext (Sum.inl.inj (hda.symm.trans (hh ▸ heb))))
  obtain ⟨g,hg⟩ := via_relation B useLeft' useRight'
    (by
      rintro a b c ⟨d,hd,hda,hdb⟩ ⟨e,he,hea,hec⟩
      have hh := nolap D (·.snd) hT d hd e he (hda.trans hea.symm)
      exact Subtype.ext (Sum.inr.inj (hdb.symm.trans (hh ▸ hec))))
    (by
      rintro a b c ⟨d,hd,hda,hdc⟩ ⟨e,he,heb,hec⟩
      have hh := nolap D (·.fst) hF d hd e he (hdc.trans hec.symm)
      exact Subtype.ext (Sum.inl.inj (hda.symm.trans (hh ▸ heb))))
  have comp : Fintype.card (Lᶜ : Set (Fin m)) = Fintype.card (Rᶜ : Set (Fin m)) := by
    change Fintype.card {i : Fin m // ¬ i∈L} = Fintype.card {i : Fin m // ¬ i∈R}
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,Fintype.card_congr f]
  let c := Fintype.equivOfCardEq comp
  have hne (i : L) : (f i).val ≠ (g i).val := by
    intro hv
    obtain ⟨a,ha,ha₁,ha₂⟩ := hf i
    obtain ⟨b,hb,hb₁,hb₂⟩ := hg i
    have he : a.edge = b.edge := by
      change s(a.fst,a.snd)=s(b.fst,b.snd)
      exact Sym2.eq_iff.mpr (Or.inr ⟨ha₁.trans hb₁.symm,ha₂.trans (congrArg Sum.inr hv |>.trans hb₂.symm)⟩)
    have hh := nolap D Dart.edge hE a ha b hb he
    have hx : Sum.inl i.val = Sum.inr (g i).val := ha₁.symm.trans (hh ▸ hb₂)
    cases hx
  have nl : Nonempty L := by
    have hDN : D ≠ [] := by
      intro hh
      cases p with
      | nil => exact hp.ne_nil rfl
      | cons _ _ => simp [D,Walk.darts] at hh
    obtain ⟨d,hd⟩ := D.exists_mem_of_ne_nil hDN
    rcases get_neighbors d with ⟨a,b,ha,_,_⟩ | ⟨a,b,ha,_,_⟩
    · exact ⟨⟨a,⟨d,hd,ha⟩⟩⟩
    · exact ⟨⟨a,(matchV _).2 ⟨d,hd,ha⟩⟩⟩
  refine ⟨expand f c,expand g c,?_ ,?_⟩
  · intro h
    obtain ⟨i⟩ := nl
    have hi := congrArg (fun e : Perm m => e i.val) h
    exact hne i ((expand_on f c i).symm.trans (hi.trans (expand_on g c i)))
  · intro i hi
    by_cases hL : i ∈ L
    · let a : L := ⟨i,hL⟩
      change (i,expand f c a.val)∈E ∧ (i,expand g c a.val)∈E
      rw [expand_on,expand_on]
      obtain ⟨p,_,hp₀,hp₁⟩ := hf a
      obtain ⟨q,_,hq₀,hq₁⟩ := hg a
      exact ⟨by simpa only [hp₀,hp₁,bip] using p.adj,by simpa only [hq₀,hq₁,bip] using q.adj⟩
    · exact False.elim (hi ((expand_off f c ⟨i,hL⟩).trans (expand_off g c ⟨i,hL⟩).symm))

theorem cycle_of_switch (E : Finset (Cell m)) (h : switch E) : ¬(bip E).IsAcyclic := by
  classical
  obtain ⟨f,g,hfg,hEdges⟩ := h
  let S : Finset (Fin m) := univ.filter (fun i => f i ≠ g i)
  have hs : ∀ i, i∈S ↔ f i≠g i := by intro; simp [S]
  let T := S.image f
  have eqT : S.image g = T := by
    ext j
    change j∈S.image g ↔ j∈S.image f
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      let k := f.symm (g i)
      have hk : f k=g i := f.apply_symm_apply _
      have hks : k∈S := (hs _).2 fun he => by
        have hki : k=i := g.injective (he.symm.trans hk)
        exact (hs i).1 hi (hki ▸ hk)
      exact mem_image.mpr ⟨k,hks,hk⟩
    · rintro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      let k := g.symm (f i)
      have hk : g k=f i := g.apply_symm_apply _
      have hks : k∈S := (hs _).2 fun he => by
        have hki : k=i := f.injective (he.trans hk)
        exact (hs i).1 hi (hki ▸ hk.symm)
      exact mem_image.mpr ⟨k,hks,hk⟩
  let F (i : ↥S) : ↥S × ↥T := (i,⟨f i,mem_image_of_mem _ i.property⟩)
  let G (i : ↥S) : ↥S × ↥T := (i,⟨g i,eqT ▸ mem_image_of_mem _ i.property⟩)
  let fE : ↥S ↪ ↥S × ↥T := ⟨F,fun _ _ h => congrArg Prod.fst h⟩
  let gE : ↥S ↪ ↥S × ↥T := ⟨G,fun _ _ h => congrArg Prod.fst h⟩
  let M : Finset (↥S × ↥T) := univ.map fE ∪ univ.map gE
  have hd : Disjoint (univ.map fE) (univ.map gE) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    obtain ⟨j,_,he⟩ := mem_map.mp hb
    have hj : j=i := congrArg Prod.fst he
    subst j
    exact (hs i).1 i.property (congrArg (fun t => t.2.val) he).symm
  have hcount : M.card = 2*S.card := by
    change (univ.map fE ∪ univ.map gE).card = _
    rw [card_union_of_disjoint hd,card_map,card_map,card_univ,Fintype.card_coe]
    omega
  have hT : T.card = S.card := card_image_of_injective _ f.injective
  let hom : (bip M) →g (bip E) :=
    ⟨Sum.map Subtype.val Subtype.val,by
      rintro (a|a) (b|b) h
      · exact h.elim
      · change (a,b)∈M at h
        change (a.val,b.val)∈E
        rcases mem_union.mp h with hx|hx
        · obtain ⟨i,_,hi⟩ := mem_map.mp hx
          have ea : i=a := congrArg Prod.fst hi
          subst i
          have eb : f a=b.val := congrArg (fun p => p.2.val) hi
          exact eb ▸ (hEdges a ((hs a).1 a.property)).1
        · obtain ⟨i,_,hi⟩ := mem_map.mp hx
          have ea : i=a := congrArg Prod.fst hi
          subst i
          have eb : g a=b.val := congrArg (fun p => p.2.val) hi
          exact eb ▸ (hEdges a ((hs a).1 a.property)).2
      · change (b,a)∈M at h
        change (b.val,a.val)∈E
        rcases mem_union.mp h with hx|hx
        · obtain ⟨i,_,hi⟩ := mem_map.mp hx
          have eb : i=b := congrArg Prod.fst hi
          subst i
          have ea : f b=a.val := congrArg (fun p => p.2.val) hi
          exact ea ▸ (hEdges b ((hs b).1 b.property)).1
        · obtain ⟨i,_,hi⟩ := mem_map.mp hx
          have eb : i=b := congrArg Prod.fst hi
          subst i
          have ea : g b=a.val := congrArg (fun p => p.2.val) hi
          exact ea ▸ (hEdges b ((hs b).1 b.property)).2
      · exact h.elim⟩
  have hi : Function.Injective hom := Sum.map_injective.mpr ⟨Subtype.val_injective,Subtype.val_injective⟩
  haveI : Nonempty (↥S ⊕ ↥T) := by
    have hmv : ∃ i, f i ≠ g i := by
      by_contra! hn
      exact hfg (Equiv.ext hn)
    obtain ⟨i,hi⟩ := hmv
    exact ⟨Sum.inl ⟨i,(hs i).2 hi⟩⟩
  have hc : Nat.card (↥S ⊕ ↥T) ≤ (bip M).edgeSet.ncard := by
    rw [bip_ncard,hcount,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_coe,
      Fintype.card_coe,hT]
    omega
  obtain ⟨v,c,hc⟩ := exists_isCycle_of_card_le hc
  intro hAc
  exact hAc (c.map hom) ((Walk.isCycle_map_iff_of_injective hi).2 hc)

theorem acyclic_switch (E : Finset (Cell m)) : (bip E).IsAcyclic ↔ ¬switch E := by
  refine ⟨fun h ha => cycle_of_switch E ha h,?_⟩
  intro h
  by_contra h'
  obtain ⟨v,c,hc⟩ := not_isAcyclic_iff_exists_isCycle.mp h'
  exact h (switch_of_cycle E c hc)

theorem delete_bip (E : Finset (Cell m)) (e : Cell m) :
    bip (E.erase e) = (bip E).deleteEdges ({spoke e} : Set (Sym2 (Fin m ⊕ Fin m))) := by
  ext x y
  rcases x with x|x <;> rcases y with y|y
  · simp [bip]
  · simp only [bip,SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff,mem_erase]
    rw [show s(Sum.inl x,Sum.inr y) = spoke (x,y) from rfl, spoke.injective.eq_iff]
    tauto
  · simp only [bip,SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff,mem_erase]
    rw [Sym2.eq_swap,show s(Sum.inl y,Sum.inr x) = spoke (y,x) from rfl, spoke.injective.eq_iff]
    tauto
  · simp [bip]

def joined (E : Finset (Cell m)) (z : Cell m) := (bip E).Reachable (.inl z.1) (.inr z.2)

theorem trim_edge (E : Finset (Cell m)) (hE : (bip E).IsAcyclic) (z : Cell m)
    (hz : joined E z) : ∃ e ∈ E, ¬joined (E.erase e) z := by
  classical
  obtain ⟨p⟩ := hz
  let c := p.toPath
  have hNE : c.val.edges ≠ [] := by
    intro he
    have hlen : c.val.length = 0 := by
      have h := congrArg List.length he
      simpa using h
    exact Sum.inl_ne_inr (Walk.eq_of_length_eq_zero hlen)
  obtain ⟨u,hu⟩ := c.val.edges.exists_mem_of_ne_nil hNE
  have he : u ∈ E.map spoke := by
    have hh := c.val.edges_subset_edgeSet hu
    rw [bip_edgeSet] at hh
    exact hh
  obtain ⟨e,hE',rfl⟩ := mem_map.mp he
  refine ⟨e,hE',?_⟩
  intro h
  unfold joined at h
  rw [delete_bip] at h
  have h' : (bip E).deleteEdges {s(Sum.inl e.1,Sum.inr e.2)} |>.Reachable (.inl z.1) (.inr z.2) := h
  obtain ⟨q,hq⟩ := reachable_deleteEdges_iff_exists_walk.mp h'
  have hpath : c = q.toPath := hE.path_unique _ _
  exact hq (q.edges_toPath_subset_edges (hpath ▸ hu))

theorem trim_all (E K : Finset (Cell m)) (hf : (bip E).IsAcyclic) :
    ∃ U ⊆ E, E.card ≤ U.card+K.card ∧ ∀ e∈K, ¬joined U e := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨E,subset_rfl,by simp,by simp⟩
  | @insert e K hnot ih =>
    obtain ⟨U,hu,hCount,hK⟩ := ih
    by_cases hJ : joined U e
    · obtain ⟨a,ha,hN⟩ := trim_edge U (hf.anti (bip_le hu)) e hJ
      refine ⟨U.erase a,(erase_subset _ _).trans hu,?_,?_⟩
      · rw [card_erase_of_mem ha,card_insert_of_notMem hnot]
        have := card_pos.mpr ⟨a,ha⟩
        omega
      · intro f hf
        rcases mem_insert.mp hf with rfl|hf
        · exact hN
        · exact fun h => hK _ hf (h.mono (bip_le (erase_subset _ _)))
    · refine ⟨U,hu,by rw [card_insert_of_notMem hnot]; omega,?_⟩
      intro f hf
      exact (mem_insert.mp hf).elim (fun h => h.symm ▸ hJ) (hK f)

theorem no_old_edge {E U : Finset (Cell m)} (hE : (bip E).IsAcyclic) (hu : U ⊆ E)
    {e : Cell m} (hIn : e∈E) (hOut : e∉U) : ¬joined U e := by
  have hs : U ⊆ E.erase e := fun a ha => mem_erase.mpr ⟨by
    intro he
    exact hOut (he ▸ ha),hu ha⟩
  intro h
  have hr := h.mono (bip_le hs)
  rw [delete_bip] at hr
  have br := isAcyclic_iff_forall_adj_isBridge.mp hE (show (bip E).Adj (.inl e.1) (.inr e.2) from hIn)
  exact isBridge_iff.mp br hr

def cover (H : Finset (Cell m)) (t : ℕ) : Prop :=
  ∃ f : Fin m ⊕ Fin m → Fin t, Function.Surjective f ∧
    ∀ j, ((bip (univ \ H)).induce {v | f v=j}).IsTree

noncomputable def minimum (H : Finset (Cell m)) := sInf {t : ℕ | cover H t}

theorem cover_exists (H : Finset (Cell m)) : ∃ t, cover H t := by
  classical
  let f := Fintype.equivFin (Fin m ⊕ Fin m)
  refine ⟨_,f,f.surjective,?_⟩
  intro j
  haveI : Nonempty {v // f v=j} := ⟨⟨f.symm j,f.apply_symm_apply _⟩⟩
  haveI : Subsingleton {v // f v=j} := ⟨fun a b => Subtype.ext (f.injective (a.property.trans b.property.symm))⟩
  exact IsTree.of_subsingleton

theorem minimum_spec (H : Finset (Cell m)) : cover H (minimum H) := by
  have h : {t : ℕ | cover H t}.Nonempty := cover_exists H
  exact Nat.sInf_mem h

theorem minimum_le (H : Finset (Cell m)) {t : ℕ} (ht : cover H t) : minimum H ≤ t :=
  Nat.sInf_le ht

theorem cover_from_forest (H U : Finset (Cell m))
    (hU : U ⊆ univ \ H) (hA : (bip U).IsAcyclic)
    (hC : ∀ e∈univ \ H, joined U e → e∈U) :
    minimum H + U.card ≤ 2*m := by
  classical
  let B := bip U
  letI : Fintype B.ConnectedComponent := Fintype.ofFinite _
  let t := Fintype.card B.ConnectedComponent
  let e : B.ConnectedComponent ≃ Fin t := Fintype.equivFin _
  let f : Fin m ⊕ Fin m → Fin t := e ∘ B.connectedComponentMk
  have hc : cover H t := by
    have hs : Function.Surjective B.connectedComponentMk :=
      fun c => c.ind (fun v => ⟨v,rfl⟩)
    refine ⟨f,e.surjective.comp hs,?_⟩
    intro j
    let C := e.symm j
    have hS : {v | f v=j} = C.supp := by
      ext v
      simp [f,C,ConnectedComponent.mem_supp_iff,Equiv.apply_eq_iff_eq_symm_apply]
    rw [hS]
    have hEq : (bip (univ \ H)).induce C.supp = B.induce C.supp := by
      ext x y
      rcases x with ⟨(x|x),hx⟩ <;> rcases y with ⟨(y|y),hy⟩
      · rfl
      · change (x,y) ∈ univ \ H ↔ (x,y)∈U
        exact ⟨fun h => hC _ h (ConnectedComponent.exact (hx.trans hy.symm)),fun h => hU h⟩
      · change (y,x) ∈ univ \ H ↔ (y,x)∈U
        exact ⟨fun h => hC _ h (ConnectedComponent.exact (hy.trans hx.symm)),fun h => hU h⟩
      · rfl
    rw [hEq]
    exact hA.isTree_connectedComponent C
  have hm := minimum_le H hc
  have ht := hA.ncard_edgeSet_add_card_connectedComponent
  simp only [bip_ncard,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin] at ht
  change U.card+t = m+m at ht
  omega

def zeros (c : Cell m → ℕ) : Finset (Cell m) := univ.filter (fun e => c e=0)

structure GoodWeights (H : Finset (Cell m)) (c : Cell m → ℕ) : Prop where
  twice : ∀ e∈H, 2≤c e
  acyclic : (bip (zeros c)).IsAcyclic
  oneMore : ∀ e, c e=1 → (bip (insert e (zeros c))).IsAcyclic

theorem sum_ind {α : Type} [Fintype α] [DecidableEq α] (D : Finset α) :
    (∑ x, if x∈D then (1:ℕ) else 0) = D.card := by
  rw [← Finset.card_filter]
  congr 1
  ext x
  simp

theorem sum_cells (m : ℕ) : (∑ _ : Cell m, (1:ℕ)) = m*m := by
  simp [Fintype.card_prod]

theorem weight_lower (H : Finset (Cell m)) (c : Cell m → ℕ) (hc : GoodWeights H c) :
    m*m+H.card+minimum H ≤ (∑ e, c e)+2*m := by
  classical
  let Z := zeros c
  let K := univ.filter (fun e => e∉H ∧ 2≤c e)
  obtain ⟨U,hu,hCount,hTrim⟩ := trim_all Z K hc.acyclic
  have qual : U ⊆ univ \ H := by
    intro e hE
    have hZ : c e=0 := (mem_filter.mp (hu hE)).2
    exact mem_sdiff.mpr ⟨mem_univ _,fun he => by have := hc.twice e he; omega⟩
  have hU : minimum H + U.card ≤ 2*m := by
    apply cover_from_forest H U qual (hc.acyclic.anti (bip_le hu))
    intro e he hJ
    by_contra hn
    by_cases hzero : c e=0
    · exact no_old_edge hc.acyclic hu (mem_filter.mpr ⟨mem_univ _,hzero⟩) hn hJ
    · by_cases hone : c e=1
      · exact no_old_edge (hc.oneMore e hone) (hu.trans (subset_insert _ _)) (mem_insert_self _ _) hn hJ
      · exact hTrim e (mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp he).2,by omega⟩) hJ
  have hb (e : Cell m) :
      1+(if e∈H then 1 else 0)+(if e∈K then 1 else 0) ≤ c e+(if e∈Z then 1 else 0) := by
    by_cases hH : e∈H
    · have htw := hc.twice e hH
      simp [hH,K,Z,zeros,show c e ≠ 0 by omega]
      omega
    · by_cases hz : c e=0
      · simp [hH,hz,K,Z,zeros]
      · by_cases htw : 2≤c e
        · simp [hH,hz,htw,K,Z,zeros] <;> omega
        · simp [hH,hz,htw,K,Z,zeros] <;> omega
  have hsum := Finset.sum_le_sum (s := (univ : Finset (Cell m))) (fun e _ => hb e)
  simp only [Finset.sum_add_distrib,sum_cells,sum_ind] at hsum
  omega

theorem bip_insert (E : Finset (Cell m)) (a : Cell m) :
    bip (insert a E) = bip E ⊔ SimpleGraph.edge (.inl a.1) (.inr a.2) := by
  apply edgeSet_injective
  rw [edgeSet_sup,bip_edgeSet,bip_edgeSet,Finset.map_insert,Finset.coe_insert]
  have hnd : s(Sum.inl a.1,Sum.inr a.2) ∉ (Sym2.diagSet : Set (Sym2 (Fin m ⊕ Fin m))) := by simp
  have he : ({s(Sum.inl a.1,Sum.inr a.2)} : Set (Sym2 (Fin m ⊕ Fin m))) \ Sym2.diagSet =
      {s(Sum.inl a.1,Sum.inr a.2)} := by
    ext t
    constructor
    · exact fun h => h.1
    · intro h
      have ht : t = s(Sum.inl a.1,Sum.inr a.2) := h
      subst t
      exact ⟨rfl,hnd⟩
  rw [edgeSet_edge,he]
  simp [spoke_val,Set.union_comm]

theorem same_support {V Λ : Type} {G : SimpleGraph V} (f : V → Λ)
    (h : ∀ a b, G.Adj a b → f a=f b) {a b : V} (p : G.Walk a b) :
    ∀ x ∈ p.support, f x=f a := by
  induction p with
  | nil => simp
  | @cons a c b e p ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · rfl
    · exact (ih x hx).trans (h a c e).symm

theorem weight_upper (H : Finset (Cell m)) :
    ∃ c : Cell m → ℕ, GoodWeights H c ∧ (∑ e, c e)+2*m = m*m+H.card+minimum H := by
  classical
  obtain ⟨f,hf,hT⟩ := minimum_spec H
  let Z := (univ \ H).filter (fun e : Cell m => f (.inl e.1)=f (.inr e.2))
  let B := bip Z
  have hAdj (u v : Fin m ⊕ Fin m) (h : B.Adj u v) : f u=f v := by
    rcases u with x|x <;> rcases v with y|y
    · exact h.elim
    · exact (mem_filter.mp (show (x,y)∈Z from h)).2
    · exact (mem_filter.mp (show (y,x)∈Z from h)).2.symm
    · exact h.elim
  have hTree (j : Fin (minimum H)) : (B.induce {v | f v=j}).IsTree := by
    have same : (B.induce {v | f v=j}) = ((bip (univ \ H)).induce {v | f v=j}) := by
      ext x y
      rcases x with ⟨(x|x),hx⟩ <;> rcases y with ⟨(y|y),hy⟩
      · rfl
      · change (x,y)∈Z ↔ (x,y)∈univ \ H
        exact ⟨fun h => (mem_filter.mp h).1,fun h => mem_filter.mpr ⟨h,hx.trans hy.symm⟩⟩
      · change (y,x)∈Z ↔ (y,x)∈univ \ H
        exact ⟨fun h => (mem_filter.mp h).1,fun h => mem_filter.mpr ⟨h,hy.trans hx.symm⟩⟩
      · rfl
    rw [same]
    exact hT j
  have hA : B.IsAcyclic := by
    intro u p hp
    let S : Set (Fin m ⊕ Fin m) := {v | f v=f u}
    have h : ∀ v∈p.support, v∈S := same_support f hAdj p
    have cyc : (p.induce S h).IsCycle := by
      let inc : (B.induce S) →g B := (Embedding.induce S).toHom
      have hin : Function.Injective inc := fun _ _ h => Subtype.ext h
      apply (Walk.isCycle_map_iff_of_injective hin).mp
      change ((p.induce S h).map (Embedding.induce S).toHom).IsCycle
      rw [Walk.map_induce]
      exact hp
    exact (hTree (f u)).isAcyclic _ cyc
  have rea (a b : Fin m ⊕ Fin m) : B.Reachable a b ↔ f a=f b := by
    constructor
    · rintro ⟨p⟩
      exact (same_support f hAdj p b p.end_mem_support).symm
    · intro h
      have hw := (hTree (f a)).connected.preconnected ⟨a,rfl⟩ ⟨b,h.symm⟩
      exact hw.map (Embedding.induce _).toHom
  have hd : Z.card+minimum H=2*m := by
    letI : Fintype B.ConnectedComponent := Fintype.ofFinite _
    let lab : B.ConnectedComponent → Fin (minimum H) :=
      Quot.lift f (fun a b h => (rea a b).1 h)
    have inj : Function.Injective lab := by
      intro a b
      refine ConnectedComponent.ind₂ (fun u v h => ConnectedComponent.sound ((rea u v).2 h)) a b
    have sur : Function.Surjective lab := by
      intro j
      obtain ⟨a,ha⟩ := hf j
      exact ⟨B.connectedComponentMk a,ha⟩
    have hs : Fintype.card B.ConnectedComponent = minimum H := by
      simpa using Fintype.card_congr (Equiv.ofBijective lab ⟨inj,sur⟩)
    have hcard := hA.ncard_edgeSet_add_card_connectedComponent
    change (bip Z).edgeSet.ncard + Nat.card B.ConnectedComponent = Nat.card (Fin m ⊕ Fin m) at hcard
    simp only [bip_ncard,Nat.card_eq_fintype_card,hs,Fintype.card_sum,Fintype.card_fin] at hcard
    omega
  let c (e : Cell m) : ℕ := if e∈H then 2 else if e∈Z then 0 else 1
  have hz : zeros c=Z := by
    ext e
    by_cases hH : e∈H
    · have hn : e∉Z := fun he => (mem_sdiff.mp (mem_filter.mp he).1).2 hH
      simp [zeros,c,hH,hn]
    · by_cases hZ : e∈Z <;> simp [zeros,c,hH,hZ]
  have hc : GoodWeights H c := by
    refine ⟨fun e he => by simp [c,he],by rwa [hz],?_⟩
    intro e he
    have hn : e∉H := fun h => by simp [c,h] at he
    have hZ : e∉Z := fun h => by simp [c,hn,h] at he
    have hJ : ¬joined Z e := by
      intro h
      exact hZ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,(rea _ _).1 h⟩)
    rw [hz,bip_insert]
    exact hA.sup_edge_of_not_reachable hJ
  refine ⟨c,hc,?_⟩
  have hp (e : Cell m) :
      c e + (if e∈Z then 1 else 0) = 1 + (if e∈H then 1 else 0) := by
    by_cases hH : e∈H
    · have hn : e∉Z := fun he => (mem_sdiff.mp (mem_filter.mp he).1).2 hH
      simp [c,hH,hn]
    · by_cases hZ : e∈Z <;> simp [c,hH,hZ]
  have hsum := Finset.sum_congr (rfl : (univ : Finset (Cell m)) = univ) (fun e _ => hp e)
  simp only [Finset.sum_add_distrib,sum_cells,sum_ind] at hsum
  omega

abbrev Bits (m : ℕ) := Fin m → Bool
abbrev Hidden (m : ℕ) := Perm m × Bits m
abbrev Probe (m : ℕ) := (Fin m → Fin 4) × (Fin m → Fin 4)

def allowed (H : Finset (Cell m)) (x : Hidden m) : Prop :=
  ∀ i, x.2 i=true → (i,x.1 i)∈H

def leftPins (p : Probe m) := univ.filter (fun i => p.1 i≠3)
def rightPins (p : Probe m) := univ.filter (fun i => p.2 i≠3)
def width (p : Probe m) := (leftPins p).card+(rightPins p).card
def fits (a : Fin 4) (b : Bool) := a=3 ∨ a=(if b then 1 else 2)
def twist (e b : Bool) := if e then !b else b

theorem twist_twice (e b : Bool) : twist e (twist e b)=b := by cases e <;> cases b <;> rfl
theorem twist_eq (e b a : Bool) : twist e b=a ↔ b=twist e a := by
  cases e <;> cases b <;> cases a <;> decide

noncomputable def tally {A : Type} [Fintype A] (P : A→Prop) : ℕ :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  (univ.filter P).card

theorem tally_as_card {A : Type} [Fintype A] (P : A→Prop) [Fintype {x // P x}] :
    tally P = Fintype.card {x // P x} := by
  letI : DecidablePred P := fun x => Classical.propDecidable (P x)
  exact (Fintype.card_subtype P).symm

theorem tally_congr {A : Type} [Fintype A] {P Q : A→Prop} (h : ∀ a, P a ↔ Q a) :
    tally P=tally Q := by
  have he : P=Q := funext (fun a => propext (h a))
  rw [he]

theorem tally_irrel {A : Type} {F G : Fintype A} {P Q : A→Prop} (h : ∀ a, P a ↔ Q a) :
    @tally A F P = @tally A G Q := by
  have hp : P=Q := funext (fun a => propext (h a))
  rw [hp]
  have hF : @Finset.univ A F = @Finset.univ A G := by
    ext a
    exact ⟨fun _ => @mem_univ A G a,fun _ => @mem_univ A F a⟩
  unfold tally
  rw [hF]

theorem tally_none {A : Type} [Fintype A] {P : A→Prop} (h : ∀ a, ¬P a) : tally P=0 := by
  letI : DecidablePred P := fun x => Classical.propDecidable (P x)
  unfold tally
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  exact h a (mem_filter.mp ha).2

theorem tally_bijection {A B : Type} [Fintype A] [Fintype B] (e : A≃B)
    (P : A→Prop) (Q : B→Prop) (h : ∀ a, P a ↔ Q (e a)) :
    tally P=tally Q := by
  classical
  rw [tally_as_card,tally_as_card]
  apply Fintype.card_congr
  exact {
    toFun := fun a => ⟨e a,(h a).1 a.property⟩
    invFun := fun b => ⟨e.symm b,(h (e.symm b)).2 (by simpa using b.property)⟩
    left_inv := fun a => Subtype.ext (e.symm_apply_apply _)
    right_inv := fun a => Subtype.ext (e.apply_symm_apply _) }

theorem tally_fixed (S : Finset (Fin m)) (a : Bits m) :
    tally (fun b : Bits m => ∀ i∈S, b i=a i) = 2^(m-S.card) := by
  classical
  let T := univ \ S
  let E : {b : Bits m // ∀ i∈S,b i=a i} ≃ (↥T → Bool) :=
    { toFun := fun b i => b.val i.val
      invFun := fun y => ⟨fun i => if h : i∈S then a i
        else y ⟨i,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩,fun i hi => by simp [hi]⟩
      left_inv := by
        intro b
        apply Subtype.ext
        funext i
        by_cases hi : i∈S
        · simpa only [dif_pos hi] using (b.property i hi).symm
        · simp only [dif_neg hi]
      right_inv := by
        intro y
        funext i
        have hi := (mem_sdiff.mp i.property).2
        simp only [dif_neg hi] }
  rw [tally_as_card,Fintype.card_congr E,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  simp [T,card_sdiff_of_subset (subset_univ S)]

theorem tally_pair (i j : Fin m) (a b : Bool) :
    tally (fun s : Bits m => s i=a ∧ s j=b) =
      if i=j then if a=b then 2^(m-1) else 0 else 2^(m-2) := by
  by_cases he : i=j
  · subst j
    by_cases hab : a=b
    · subst b
      rw [ite_eq_left rfl,ite_eq_left rfl]
      have hs := tally_fixed ({i} : Finset _) (fun _ => a)
      rw [card_singleton] at hs
      rw [← hs]
      apply tally_congr
      intro s
      simp
    · simp only [ite_true,ite_eq_right hab]
      exact tally_none (fun s h => hab (h.1.symm.trans h.2))
  · rw [ite_eq_right he]
    have hs := tally_fixed ({i,j} : Finset _) (fun t => if t=i then a else b)
    rw [card_pair he] at hs
    rw [← hs]
    apply tally_congr
    intro s
    simp [Ne.symm he]

noncomputable def answer (x : Hidden m) (p : Probe m) : ℕ :=
  tally (fun s : Bits m => ∀ i, fits (p.1 i) (s i) ∧ fits (p.2 (x.1 i)) (twist (x.2 i) (s i)))

def rightArr (x : Hidden m) : Bits m ≃ Bits m where
  toFun s j := twist (x.2 (x.1.symm j)) (s (x.1.symm j))
  invFun s i := twist (x.2 i) (s (x.1 i))
  left_inv s := by funext i; simp [twist_twice]
  right_inv s := by funext i; simp [twist_twice]

theorem left_answer (x : Hidden m) (p : Probe m) (h : rightPins p=∅) :
    answer x p = tally (fun s : Bits m => ∀ i, fits (p.1 i) (s i)) := by
  have hp : ∀ j, p.2 j=3 := by
    intro j
    by_contra hn
    have hm : j∈rightPins p := by simp [rightPins,hn]
    rw [h] at hm
    exact notMem_empty j hm
  apply tally_congr
  intro s
  simp [hp,fits]

theorem right_answer (x : Hidden m) (p : Probe m) (h : leftPins p=∅) :
    answer x p = tally (fun s : Bits m => ∀ j, fits (p.2 j) (s j)) := by
  have hp : ∀ j, p.1 j=3 := by
    intro j
    by_contra hn
    have hm : j∈leftPins p := by simp [leftPins,hn]
    rw [h] at hm
    exact notMem_empty j hm
  unfold answer
  apply tally_bijection (rightArr x)
  intro s
  constructor
  · intro hs j
    simpa [rightArr] using (hs (x.1.symm j)).2
  · intro hs i
    exact ⟨Or.inl (hp i),by simpa [rightArr] using hs (x.1 i)⟩

def status (x : Hidden m) (e : Cell m) : Option Bool :=
  if x.1 e.1=e.2 then some (x.2 e.1) else none

theorem query_fits : ∀ (a : Fin 4) (b : Bool), a≠3 → a≠0 →
    (fits a b ↔ b=decide (a=1)) := by
  unfold fits
  decide +kernel

theorem fits_not0 : ∀ b, ¬fits 0 b := by unfold fits; decide +kernel

theorem cross_answer (x : Hidden m) (p : Probe m) (e : Cell m)
    (hL : leftPins p={e.1}) (hR : rightPins p={e.2}) :
    answer x p =
      if p.1 e.1=0 ∨ p.2 e.2=0 then 0 else
        match status x e with
        | none => 2^(m-2)
        | some sign =>
            if decide (p.1 e.1=1)=twist sign (decide (p.2 e.2=1)) then 2^(m-1) else 0 := by
  let i := e.1
  let j := e.2
  let k := x.1.symm j
  have hk : x.1 k=j := x.1.apply_symm_apply _
  have hleft (t : Fin m) : p.1 t≠3 ↔ t=i := by
    have hd : t∈leftPins p ↔ p.1 t≠3 := by simp [leftPins]
    rw [hL,mem_singleton] at hd
    exact hd.symm
  have hright (t : Fin m) : p.2 t≠3 ↔ t=j := by
    have hd : t∈rightPins p ↔ p.2 t≠3 := by simp [rightPins]
    rw [hR,mem_singleton] at hd
    exact hd.symm
  have shape (s : Bits m) :
      (∀ t, fits (p.1 t) (s t) ∧ fits (p.2 (x.1 t)) (twist (x.2 t) (s t))) ↔
        fits (p.1 i) (s i) ∧ fits (p.2 j) (twist (x.2 k) (s k)) := by
    constructor
    · intro h
      exact ⟨(h i).1,by simpa only [hk] using (h k).2⟩
    · rintro ⟨hi,hj⟩ t
      constructor
      · by_cases he : t=i
        · exact he ▸ hi
        · exact Or.inl (not_not.mp (fun hh => he ((hleft t).1 hh)))
      · by_cases he : x.1 t=j
        · have ht : t=k := x.1.injective (he.trans hk.symm)
          subst t
          rwa [hk]
        · exact Or.inl (not_not.mp (fun hh => he ((hright (x.1 t)).1 hh)))
  unfold answer
  rw [tally_congr shape]
  by_cases hbad : p.1 i=0 ∨ p.2 j=0
  · change tally _ = if p.1 i=0 ∨ p.2 j=0 then 0 else _
    rw [ite_eq_left hbad]
    apply tally_none
    intro s hs
    rcases hbad with h|h
    · exact fits_not0 _ (h ▸ hs.1)
    · exact fits_not0 _ (h ▸ hs.2)
  have hL0 : p.1 i≠0 := fun h => hbad (Or.inl h)
  have hR0 : p.2 j≠0 := fun h => hbad (Or.inr h)
  have he (s : Bits m) :
      (fits (p.1 i) (s i) ∧ fits (p.2 j) (twist (x.2 k) (s k))) ↔
        s i=decide (p.1 i=1) ∧ s k=twist (x.2 k) (decide (p.2 j=1)) := by
    rw [query_fits _ _ ((hleft i).2 rfl) hL0,query_fits _ _ ((hright j).2 rfl) hR0,twist_eq]
  rw [tally_congr he,tally_pair]
  change _ = if p.1 i=0 ∨ p.2 j=0 then 0 else _
  rw [ite_eq_right hbad]
  by_cases h : i=k
  · have hcall : x.1 e.1=e.2 := (congrArg x.1 h).trans hk
    have hbit : x.2 k = x.2 e.1 := congrArg x.2 h.symm
    simp only [ite_eq_left h,status,ite_eq_left hcall,hbit]
    simp [i,j,hcall]
  · have hcall : x.1 e.1≠e.2 := fun he => h (x.1.injective (he.trans hk.symm))
    simp [h,status,hcall]

noncomputable def recognize (p : Probe m) : Option (Cell m) := by
  classical
  exact if h : ∃ e : Cell m, leftPins p={e.1} ∧ rightPins p={e.2} then some (Classical.choose h) else none

theorem diff_recognized (p : Probe m) (hp : width p≤2) (x y : Hidden m)
    (hd : answer x p≠answer y p) :
    ∃ e, recognize p=some e ∧ status x e≠status y e := by
  classical
  have hL : (leftPins p).Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    exact hd ((right_answer x p he).trans (right_answer y p he).symm)
  have hR : (rightPins p).Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    exact hd ((left_answer x p he).trans (left_answer y p he).symm)
  have hL1 : (leftPins p).card=1 := by
    have h1 := card_pos.mpr hL
    have h2 := card_pos.mpr hR
    unfold width at hp
    omega
  have hR1 : (rightPins p).card=1 := by
    have h2 := card_pos.mpr hR
    unfold width at hp
    omega
  obtain ⟨i,hi⟩ := card_eq_one.mp hL1
  obtain ⟨j,hj⟩ := card_eq_one.mp hR1
  have hex : ∃ e : Cell m, leftPins p={e.1} ∧ rightPins p={e.2} := ⟨(i,j),hi,hj⟩
  let e := Classical.choose hex
  have hh := Classical.choose_spec hex
  refine ⟨e,by simp [recognize,hex,e],?_⟩
  intro hs
  apply hd
  rw [cross_answer x p e hh.1 hh.2,cross_answer y p e hh.1 hh.2,hs]

def both (e : Cell m) : Probe m :=
  (fun i => if i=e.1 then 1 else 3,fun j => if j=e.2 then 1 else 3)

theorem bothL (e : Cell m) : leftPins (both e)={e.1} := by
  ext i
  by_cases he : i=e.1 <;> simp [both,leftPins,he]

theorem bothR (e : Cell m) : rightPins (both e)={e.2} := by
  ext i
  by_cases he : i=e.2 <;> simp [both,rightPins,he]

def code (m : ℕ) : Option Bool → ℕ
  | none => 2^(m-2)
  | some false => 2^(m-1)
  | some true => 0

theorem code_both (x : Hidden m) (e : Cell m) : answer x (both e)=code m (status x e) := by
  rw [cross_answer x (both e) e (bothL e) (bothR e)]
  cases h : status x e with
  | none => simp [both,code]
  | some b => cases b <;> simp [both,code,twist]

theorem none_two (x : Hidden m) (e : Cell m) (h : status x e=none) : 2 ≤ m := by
  have hn : e.1≠x.1.symm e.2 := by
    intro he
    have hh : x.1 e.1=e.2 := (congrArg x.1 he).trans (x.1.apply_symm_apply e.2)
    simp [status,hh] at h
  have hc := card_le_card (subset_univ ({e.1,x.1.symm e.2} : Finset _))
  simpa [card_pair hn] using hc

theorem both_distinguish (x y : Hidden m) (e : Cell m) (h : status x e≠status y e) :
    answer x (both e)≠answer y (both e) := by
  rw [code_both,code_both]
  have hp : 0 < (2:ℕ)^(m-1) := by positivity
  have hq : 0 < (2:ℕ)^(m-2) := by positivity
  have hlt (hm : 2 ≤ m) : (2:ℕ)^(m-2) < 2^(m-1) := by
    conv_rhs => rw [show m-1=m-2+1 by omega,pow_succ]
    omega
  cases hx : status x e with
  | none =>
    have hh := hlt (none_two x e hx)
    cases hy : status y e with
    | none => exact False.elim (h (hx.trans hy.symm))
    | some b => cases b <;> simp_all [code,ne_of_lt hh,ne_of_gt hq]
  | some b =>
    cases hy : status y e with
    | none =>
      have hh := hlt (none_two y e hy)
      cases b <;> simp_all [code,ne_of_gt hh,ne_of_lt hq]
    | some a =>
      cases a <;> cases b <;> simp_all [code,ne_of_gt hp,ne_of_lt hp]

def protects {q : ℕ} (H : Finset (Cell m)) (bank : Fin q → Probe m) : Prop :=
  ∀ x y : Hidden m, allowed H x → allowed H y →
    ∀ lost : Option (Fin q),
      (∀ t : Fin q, some t ≠ lost → answer x (bank t) = answer y (bank t)) → x=y

noncomputable def differences {q : ℕ} (bank : Fin q → Probe m) (x y : Hidden m) : Finset (Fin q) := by
  classical exact univ.filter (fun t => answer x (bank t) ≠ answer y (bank t))

theorem mem_differences {q : ℕ} (bank : Fin q → Probe m) (x y : Hidden m) (t : Fin q) :
    t∈differences bank x y ↔ answer x (bank t)≠answer y (bank t) := by
  classical simp [differences]

theorem small_not_distinct {q : ℕ} {H : Finset (Cell m)} {bank : Fin q → Probe m}
    (h : protects H bank) (x y : Hidden m) (hx : allowed H x) (hy : allowed H y)
    (hc : (differences bank x y).card ≤ 1) : x=y := by
  classical
  by_cases h0 : (differences bank x y).card=0
  · apply h x y hx hy none
    intro i _
    by_contra hn
    have hm := (mem_differences bank x y i).2 hn
    rw [card_eq_zero.mp h0] at hm
    exact notMem_empty i hm
  · obtain ⟨i,hi⟩ := card_eq_one.mp (show (differences bank x y).card=1 by omega)
    apply h x y hx hy (some i)
    intro t ht
    by_contra hn
    have hm := (mem_differences bank x y t).2 hn
    rw [hi,mem_singleton] at hm
    exact ht (congrArg some hm)

theorem unsigned_diff {f g : Perm m} {e : Cell m}
    (he : status (f,fun _ => false) e ≠ status (g,fun _ => false) e) :
    f e.1 ≠ g e.1 ∧ (f e.1=e.2 ∨ g e.1=e.2) := by
  have h0 : f e.1 ≠ g e.1 := fun h => he (by simp [status,h])
  have h1 : f e.1=e.2 ∨ g e.1=e.2 := by
    by_contra! hh
    exact he (by simp [status,hh.1,hh.2])
  exact ⟨h0,h1⟩

theorem bank_lower {q : ℕ} (H : Finset (Cell m)) (bank : Fin q → Probe m)
    (hw : ∀ j, width (bank j)≤2) (hp : protects H bank) :
    ∃ c : Cell m → ℕ, GoodWeights H c ∧ (∑ e,c e)≤q := by
  classical
  let hits (e : Cell m) := (univ : Finset (Fin q)).filter (fun t => recognize (bank t) = some e)
  let c (e : Cell m) := (hits e).card
  have hit (e : Cell m) (t : Fin q) : t∈hits e ↔ recognize (bank t)=some e := by simp [hits]
  have cap (x y : Hidden m) (hx : allowed H x) (hy : allowed H y) (a : Option (Cell m))
      (ha : ∀ e, some e=a → c e≤1)
      (Hdif : ∀ e, status x e ≠ status y e → c e=0 ∨ some e=a) : x=y := by
    apply small_not_distinct hp x y hx hy
    have recognize_only (t : Fin q) (ht : t∈differences bank x y) :
        ∃ e, recognize (bank t)=some e ∧ some e=a := by
      obtain ⟨e,he,hd⟩ := diff_recognized _ (hw t) x y ((mem_differences bank x y t).1 ht)
      have hpos : 0<c e := card_pos.mpr ⟨t,(hit e t).2 he⟩
      exact ⟨e,he,(Hdif e hd).resolve_left (Nat.ne_of_gt hpos)⟩
    cases a with
    | none =>
      have hE : differences bank x y = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨e,_,he⟩ := recognize_only t ht
        cases he
      simp [hE]
    | some a =>
      apply le_trans (card_le_card (t := hits a) ?_) (ha a rfl)
      intro t ht
      obtain ⟨e,he,ha⟩ := recognize_only t ht
      have eq : e=a := Option.some.inj ha
      exact (hit _ _).2 (eq ▸ he)
  refine ⟨c,⟨?_,?_,?_⟩,?_⟩
  · intro e he
    by_contra! hc
    let f := Equiv.swap e.1 e.2
    let x : Hidden m := (f,fun _ => false)
    let y : Hidden m := (f,fun i => decide (i=e.1))
    have hf : f e.1=e.2 := Equiv.swap_apply_left _ _
    have hallow : allowed H y := by
      intro i hi
      have ee : i=e.1 := of_decide_eq_true hi
      subst i
      change (e.1,f e.1)∈H
      rwa [hf]
    have hne : x≠y := by
      intro hh
      have hh' := congrArg (fun z : Hidden m => z.2 e.1) hh
      simp [x,y] at hh'
    apply hne
    apply cap x y (by simp [allowed,x]) hallow (some e) (fun a h => by
      have e := Option.some.inj h
      subst a
      omega) _
    intro j hj
    right
    congr
    by_contra hj'
    apply hj
    by_cases h1 : j.1=e.1
    · have h2 : j.2≠e.2 := fun he => hj' (Prod.ext h1 he)
      have hh : f j.1≠j.2 := by rw [h1,hf]; exact Ne.symm h2
      simp [status,x,y,hh]
    · simp [status,x,y,h1]
  · apply (acyclic_switch _).2
    rintro ⟨f,g,hne,hfg⟩
    apply hne
    have hEq := cap (f,fun _ => false) (g,fun _ => false) (by simp [allowed])
      (by simp [allowed]) none (by simp) (fun e he => ?_)
    · exact congrArg Prod.fst hEq
    · left
      obtain ⟨hn,he⟩ := unsigned_diff he
      have hd : e∈zeros c := by
        rcases he with he|he
        · have ee : (e.1,f e.1) = e := Prod.ext rfl he
          rw [← ee]
          exact (hfg e.1 hn).1
        · have ee : (e.1,g e.1) = e := Prod.ext rfl he
          rw [← ee]
          exact (hfg e.1 hn).2
      exact (mem_filter.mp hd).2
  · intro a ha
    apply (acyclic_switch _).2
    rintro ⟨f,g,hne,hfg⟩
    apply hne
    have hEq := cap (f,fun _ => false) (g,fun _ => false) (by simp [allowed])
      (by simp [allowed]) (some a) (fun b h => (Option.some.inj h).symm ▸ ha.le) (fun e he => ?_)
    · exact congrArg Prod.fst hEq
    · obtain ⟨hn,he⟩ := unsigned_diff he
      have hd : e ∈ insert a (zeros c) := by
        rcases he with he|he
        · have ee : (e.1,f e.1) = e := Prod.ext rfl he
          rw [← ee]
          exact (hfg e.1 hn).1
        · have ee : (e.1,g e.1) = e := Prod.ext rfl he
          rw [← ee]
          exact (hfg e.1 hn).2
      rcases mem_insert.mp hd with rfl|hd
      · exact Or.inr rfl
      · exact Or.inl (mem_filter.mp hd).2
  · unfold c hits
    simp only [card_filter]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ : Fin q, (1:ℕ) := by
        apply sum_le_sum
        intro t _
        cases h : recognize (bank t) with
        | none => simp [h]
        | some e => simp [h]
      _ = _ := by simp

theorem bit_diff (a b : Bool) (h : a≠b) : a=true ∨ b=true := by cases a <;> cases b <;> simp_all

theorem bank_upper {q : ℕ} (H : Finset (Cell m)) (c : Cell m → ℕ) (hc : GoodWeights H c)
    (hq : (∑ e,c e) ≤ q) :
    ∃ bank : Fin q → Probe m, (∀ j, width (bank j)≤2) ∧ protects H bank := by
  classical
  let T := Σ e : Cell m, Fin (c e)
  have hT : Fintype.card T = (∑ e,c e) := by simp [T,Fintype.card_sigma]
  let e0 := Fintype.equivFinOfCardEq hT
  let enc : T ↪ Fin q :=
    ⟨fun a => ⟨(e0 a).val,(e0 a).isLt.trans_le hq⟩,
      fun a b h => e0.injective (Fin.ext (congrArg (fun i : Fin q => i.val) h))⟩
  let dummy : Probe m := (fun _ => 3,fun _ => 3)
  let bank (i : Fin q) : Probe m :=
    if h : ∃ a, enc a=i then both (Classical.choose h).1 else dummy
  have at_enc (a : T) : bank (enc a)=both a.1 := by
    have ha : ∃ b, enc b=enc a := ⟨a,rfl⟩
    simp only [bank,dif_pos ha]
    rw [enc.injective (Classical.choose_spec ha)]
  refine ⟨bank,?_,?_⟩
  · intro i
    by_cases h : ∃ a, enc a=i
    · obtain ⟨a,rfl⟩ := h
      simp [at_enc,width,bothL,bothR]
    · simp [bank,h,dummy,width,leftPins,rightPins]
  · intro x y hx hy lost agree
    have at_lost (a : T) (ha : status x a.1≠status y a.1) : some (enc a)=lost := by
      by_contra hn
      have h := agree _ hn
      rw [at_enc] at h
      exact both_distinguish x y a.1 ha h
    have same (a b : T) (ha : status x a.1≠status y a.1) (hb : status x b.1≠status y b.1) : a=b :=
      enc.injective (Option.some.inj ((at_lost a ha).trans (at_lost b hb).symm))
    have lt2 (e : Cell m) (he : status x e≠status y e) : c e < 2 := by
      by_contra! hn
      have h := same (⟨e,⟨0,by omega⟩⟩ : T) ⟨e,⟨1,by omega⟩⟩ he he
      exact Nat.zero_ne_one (congrArg (fun s : T => s.2.val) h)
    by_cases hPerm : x.1=y.1
    · refine Prod.ext hPerm (funext fun i => ?_)
      by_contra hd
      let e : Cell m := (i,x.1 i)
      have hH : e∈H := by
        rcases bit_diff (x.2 i) (y.2 i) hd with ht|ht
        · exact hx _ ht
        · change (i,x.1 i)∈H
          rw [hPerm]
          exact hy i ht
      have hS : status x e≠status y e := by simp [status,e,hPerm,hd]
      exact (not_lt_of_ge (hc.twice e hH)) (lt2 e hS)
    · exfalso
      have moving (E : Finset (Cell m)) (hE : ∀ e, status x e≠status y e → e∈E) : switch E := by
        refine ⟨x.1,y.1,hPerm,?_⟩
        intro i hi
        exact ⟨hE _ (by simp [status,Ne.symm hi]),hE _ (by simp [status,hi])⟩
      by_cases hex : ∃ e, 0<c e ∧ status x e≠status y e
      · obtain ⟨e,hpos,hd⟩ := hex
        have he : c e=1 := by have := lt2 e hd; omega
        apply (acyclic_switch _).1 (hc.oneMore e he)
        apply moving
        intro b hb
        by_cases hcb : c b=0
        · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hcb⟩)
        · have h := same (⟨b,⟨0,by omega⟩⟩ : T) ⟨e,⟨0,hpos⟩⟩ hb hd
          exact mem_insert.mpr (Or.inl (congrArg Sigma.fst h))
      · apply (acyclic_switch _).1 hc.acyclic
        apply moving
        intro b hb
        exact mem_filter.mpr ⟨mem_univ _,by by_contra hn; exact hex ⟨b,by omega,hb⟩⟩

theorem solve (H : Finset (Cell m)) (q : ℕ) :
    (∃ bank : Fin q → Probe m, (∀ j, width (bank j)≤2) ∧ protects H bank) ↔
    m*m+H.card+minimum H ≤ q+2*m := by
  constructor
  · rintro ⟨bank,hw,hp⟩
    obtain ⟨c,hc,hq⟩ := bank_lower H bank hw hp
    exact (weight_lower H c hc).trans (Nat.add_le_add_right hq _)
  · intro h
    obtain ⟨c,hc,he⟩ := weight_upper H
    exact bank_upper H c hc (by omega)

end PEqualNP.Outside.L_lib_1868_aux

theorem PEqualNP.Outside.L_lib_1868 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m : Nat) (H : Finset (Fin m × Fin m)),
  let I := Fin m
  let Perm := Equiv.Perm I
  let Hidden := Perm × (I → Bool)
  let allowed := fun (x : Hidden) => ∀ i, x.2 i = true → (i, x.1 i) ∈ H
  let Probe := (I → Fin 4) × (I → Fin 4)
  let width := fun (p : Probe) =>
    (Finset.univ.filter (fun i => p.1 i ≠ 3)).card +
    (Finset.univ.filter (fun i => p.2 i ≠ 3)).card
  let fits := fun (a : Fin 4) (v : Bool) => a = 3 ∨ a = (if v then 1 else 2)
  let ans := fun (x : Hidden) (p : Probe) =>
    (Finset.univ.filter (fun s : I → Bool => ∀ i,
      fits (p.1 i) (s i) ∧ fits (p.2 (x.1 i)) (if x.2 i then !(s i) else s i))).card
  let G := SimpleGraph.fromRel (fun a b : Sum I I =>
    ∃ i j : I, a = Sum.inl i ∧ b = Sum.inr j ∧ (i,j) ∉ H)
  let treeCover := fun (p : Nat) => ∃ f : Sum I I → Fin p,
    Function.Surjective f ∧ ∀ j : Fin p, (G.induce {v | f v = j}).IsTree
  let τ := sInf {p : Nat | treeCover p}
  ∀ q : Nat,
    (∃ bank : Fin q → Probe, (∀ j, width (bank j) ≤ 2) ∧
      ∀ x y : Hidden, allowed x → allowed y →
        ∀ lost : Option (Fin q),
          (∀ t : Fin q, some t ≠ lost → ans x (bank t) = ans y (bank t)) → x = y) ↔
    m*m + H.card + τ ≤ q + 2*m := by
  intro m H I Perm Hidden allowed Probe width fits ans G treeCover τ q
  have filter_irrel (P : I→Prop) (D E : DecidablePred P) :
      @Finset.filter I P D Finset.univ = @Finset.filter I P E Finset.univ := by
    rw [Subsingleton.elim D E]
  have wEq (p : Probe) : width p = PEqualNP.Outside.L_lib_1868_aux.width p := by
    exact congrArg₂ (fun (A B : Finset I) => A.card+B.card)
      (filter_irrel (fun i => p.1 i≠3) _ _) (filter_irrel (fun i => p.2 i≠3) _ _)
  have hFits (a : Fin 4) (b : Bool) : fits a b ↔ PEqualNP.Outside.L_lib_1868_aux.fits a b := by
    cases b <;> simp [fits,PEqualNP.Outside.L_lib_1868_aux.fits]
  have aEq (x : Hidden) (p : Probe) : ans x p = PEqualNP.Outside.L_lib_1868_aux.answer x p := by
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    have hTwist (a b : Bool) : (if a then !b else b) = PEqualNP.Outside.L_lib_1868_aux.twist a b := by
      cases a <;> simp [PEqualNP.Outside.L_lib_1868_aux.twist]
    change PEqualNP.Outside.L_lib_1868_aux.tally (fun s : I→Bool => ∀ i,
      fits (p.1 i) (s i) ∧ fits (p.2 (x.1 i)) (if x.2 i then !(s i) else s i)) = _
    unfold PEqualNP.Outside.L_lib_1868_aux.answer
    apply PEqualNP.Outside.L_lib_1868_aux.tally_irrel
    intro s
    simp only [hFits,hTwist]
    exact Iff.rfl
  have hG : G = PEqualNP.Outside.L_lib_1868_aux.bip (Finset.univ \ H) := by
    ext x y
    rcases x with x|x <;> rcases y with y|y <;>
      simp [G,SimpleGraph.fromRel,PEqualNP.Outside.L_lib_1868_aux.bip]
  have hτ : τ = PEqualNP.Outside.L_lib_1868_aux.minimum H := by
    have hCover (t : ℕ) : treeCover t ↔ PEqualNP.Outside.L_lib_1868_aux.cover H t := by
      change (∃ f : Sum I I→Fin t, Function.Surjective f ∧ ∀ j, (G.induce {v | f v=j}).IsTree) ↔ _
      rw [hG]
      rfl
    exact congrArg sInf (Set.ext hCover)
  rw [hτ]
  have h := PEqualNP.Outside.L_lib_1868_aux.solve H q
  constructor
  · rintro ⟨bank,hw,hp⟩
    apply h.1
    refine ⟨bank,fun j => by rw [← wEq]; exact hw j,?_⟩
    intro x y hx hy lost same
    apply hp x y hx hy lost
    intro j hj
    rw [aEq,aEq]
    exact same j hj
  · intro hq
    obtain ⟨bank,hw,hp⟩ := h.2 hq
    refine ⟨bank,fun j => by rw [wEq]; exact hw j,?_⟩
    intro x y hx hy lost same
    apply hp x y hx hy lost
    intro j hj
    rw [← aEq,← aEq]
    exact same j hj
