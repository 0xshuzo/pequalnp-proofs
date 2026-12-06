import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3367_aux

open Finset

private def Mono {α : Type} (x : α → Bool) : Prop := ∃ c, ∀ u, x u = c

private theorem mono_alt {α : Type} {x : α → Bool} :
    Mono x ↔ ∀ u v, x u = x v := by
  constructor
  · rintro ⟨c,h⟩ u v
    exact (h u).trans (h v).symm
  · intro h
    by_cases he : Nonempty α
    · obtain ⟨u⟩ := he
      exact ⟨x u,fun v => h v u⟩
    · exact ⟨false,fun v => False.elim (he ⟨v⟩)⟩

private structure Graph (α β : Type) where
  l : β → α
  r : β → α

private def Graph.Loopless {α β : Type} (G : Graph α β) : Prop := ∀ e, G.l e ≠ G.r e

private noncomputable def Graph.cut {α β : Type} [Fintype β]
    (G : Graph α β) (x : α → Bool) : Finset β := by
  classical
  exact univ.filter (fun e => x (G.l e) ≠ x (G.r e))

private theorem Graph.mem_cut {α β : Type} [Fintype β] {G : Graph α β}
    {x : α → Bool} {e : β} : e ∈ G.cut x ↔ x (G.l e) ≠ x (G.r e) := by
  classical
  simp [Graph.cut]

private def Graph.Robust {α β : Type} [Fintype β] (G : Graph α β) (k : ℕ) : Prop :=
  ∀ x, ¬ Mono x → k ≤ (G.cut x).card

private def Graph.Together {α β : Type} [Fintype β] (G : Graph α β) (e f : β) : Prop := by
  classical
  exact e = f ∨ ∃ x, G.cut x = {e,f}

private theorem xor_cross : ∀ a b c d : Bool,
    (Bool.xor a c ≠ Bool.xor b d) ↔ ((a ≠ b ∧ c = d) ∨ (a = b ∧ c ≠ d)) := by
  decide +kernel

private theorem xor_eq : ∀ a b c d : Bool,
    Bool.xor a b = Bool.xor c d ↔ Bool.xor a c = Bool.xor b d := by
  decide +kernel

private theorem xor_false : ∀ a b : Bool, Bool.xor a b = false ↔ a = b := by
  decide +kernel

private theorem Graph.Together.trans {α β : Type} [Fintype β] {G : Graph α β} {e f g : β}
    (h : G.Together e f) (h' : G.Together f g) : G.Together e g := by
  classical
  rcases h with rfl | ⟨x,hx⟩
  · exact h'
  rcases h' with rfl | ⟨y,hy⟩
  · exact Or.inr ⟨x,hx⟩
  by_cases heg : e = g
  · exact Or.inl heg
  by_cases hef : e = f
  · subst f
    exact Or.inr ⟨y,hy⟩
  by_cases hfg : f = g
  · subst g
    exact Or.inr ⟨x,hx⟩
  refine Or.inr ⟨fun u => Bool.xor (x u) (y u),?_⟩
  ext d
  have ha : x (G.l d) ≠ x (G.r d) ↔ d = e ∨ d = f := by
    rw [← Graph.mem_cut (G := G),hx]
    simp
  have hb : y (G.l d) ≠ y (G.r d) ↔ d = f ∨ d = g := by
    rw [← Graph.mem_cut (G := G),hy]
    simp
  have ha' : x (G.l d) = x (G.r d) ↔ ¬ (d = e ∨ d = f) :=
    not_not.symm.trans (not_congr ha)
  have hb' : y (G.l d) = y (G.r d) ↔ ¬ (d = f ∨ d = g) :=
    not_not.symm.trans (not_congr hb)
  rw [Graph.mem_cut,xor_cross,ha,hb,ha',hb']
  by_cases h₁ : d = e <;> by_cases h₂ : d = f <;> by_cases h₃ : d = g <;>
    simp_all

private def Graph.classRel {α β : Type} [Fintype β] (G : Graph α β) : Setoid β where
  r := G.Together
  iseqv := by
    classical
    refine ⟨fun _ => Or.inl rfl, ?_, fun h h' => h.trans h'⟩
    intro e f h
    rcases h with he | ⟨x,hx⟩
    · exact Or.inl he.symm
    · refine Or.inr ⟨x,?_⟩
      rw [hx,pair_comm]

private abbrev Classes {α β : Type} [Fintype β] (G : Graph α β) := Quotient G.classRel

private def Graph.cls {α β : Type} [Fintype β] (G : Graph α β) (e : β) : Classes G :=
  Quotient.mk _ e

private theorem Graph.cls_iff {α β : Type} [Fintype β] {G : Graph α β} {e f : β} :
    G.cls e = G.cls f ↔ G.Together e f := by
  change Quotient.mk G.classRel e = Quotient.mk G.classRel f ↔ G.classRel.r e f
  exact ⟨Quotient.exact,Quotient.sound⟩

private theorem Graph.cls_surj {α β : Type} [Fintype β] (G : Graph α β) :
    Function.Surjective G.cls := fun c => ⟨c.out,Quotient.out_eq c⟩

private def Graph.relation {α β : Type} (G : Graph α β) (K : Finset β) (u v : α) : Prop :=
  ∃ e, e ∉ K ∧ u = G.l e ∧ v = G.r e

private abbrev Merge {α β : Type} (G : Graph α β) (K : Finset β) :=
  Quotient (Relation.EqvGen.setoid (G.relation K))

private def Graph.cpt {α β : Type} (G : Graph α β) (K : Finset β) (v : α) : Merge G K :=
  Quotient.mk _ v

private theorem Graph.cpt_surj {α β : Type} (G : Graph α β) (K : Finset β) :
    Function.Surjective (G.cpt K) := fun q => ⟨q.out,Quotient.out_eq q⟩

private theorem Graph.cpt_eq_of_nonrep {α β : Type} {G : Graph α β} {K : Finset β}
    {e : β} (h : e ∉ K) : G.cpt K (G.l e) = G.cpt K (G.r e) :=
  Quotient.sound (.rel _ _ ⟨e,h,rfl,rfl⟩)

private theorem Graph.agree_cpt {α β : Type} {G : Graph α β} {K : Finset β} {z : α → Bool}
    (hz : ∀ e ∉ K, z (G.l e) = z (G.r e)) {u v : α}
    (h : G.cpt K u = G.cpt K v) : z u = z v := by
  have h' : Relation.EqvGen (G.relation K) u v := Quotient.exact h
  clear h
  induction h' with
  | rel _ _ h => obtain ⟨e,he,rfl,rfl⟩ := h; exact hz e he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ha hb => exact ha.trans hb

private theorem Graph.merge_bound {α β : Type} [Fintype α] [Fintype β] (G : Graph α β)
    (K : Finset β) [Fintype (Merge G K)] :
    Fintype.card α ≤ Fintype.card (Merge G K) + Fintype.card β - K.card := by
  classical
  let f (x : α → Bool) :
      (Merge G K → Bool) × ((↥(univ \ K) : Type) → Bool) :=
    (fun q => x q.out,fun e => Bool.xor (x (G.l e.val)) (x (G.r e.val)))
  have hf : Function.Injective f := by
    intro x y h
    funext u
    have Hq := congrFun (congrArg Prod.fst h) (G.cpt K u)
    change x (G.cpt K u).out = y (G.cpt K u).out at Hq
    have hE (e : β) (he : e ∉ K) :
        Bool.xor (x (G.l e)) (y (G.l e)) = Bool.xor (x (G.r e)) (y (G.r e)) :=
      (xor_eq _ _ _ _).mp (congrFun (congrArg Prod.snd h) ⟨e,by simp [he]⟩)
    have he := G.agree_cpt (z := fun v => Bool.xor (x v) (y v)) hE (Quotient.out_eq (G.cpt K u))
    change Bool.xor (x (G.cpt K u).out) (y (G.cpt K u).out) = Bool.xor (x u) (y u) at he
    apply (xor_false _ _).mp
    rw [← he,Hq]
    exact (xor_false _ _).mpr rfl
  have hb := Fintype.card_le_of_injective f hf
  have hc : K.card ≤ Fintype.card β := by simpa using card_le_card (subset_univ K)
  have hle : 2 ^ Fintype.card α ≤
      (2:ℕ) ^ (Fintype.card (Merge G K) + (Fintype.card β - K.card)) := by
    rw [pow_add]
    simpa [Fintype.card_fun,card_sdiff_of_subset (subset_univ K)] using hb
  have hv := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  omega

private noncomputable def mark {α : Type} (q v : α) : Bool :=
  @decide (v = q) (Classical.propDecidable _)

private theorem Graph.sum_single_cuts {α β : Type} [Fintype β] (G : Graph α β)
    (K : Finset β) [Fintype (Merge G K)] :
    (∑ q : Merge G K, (G.cut (fun v => mark q (G.cpt K v))).card) ≤ 2 * K.card := by
  classical
  have hEq (q : Merge G K) :
      G.cut (fun v => mark q (G.cpt K v)) =
        K.filter (fun e => mark q (G.cpt K (G.l e)) ≠ mark q (G.cpt K (G.r e))) := by
    ext e
    rw [Graph.mem_cut,mem_filter]
    refine ⟨fun h => ⟨?_,h⟩,And.right⟩
    by_contra he
    exact h (by rw [G.cpt_eq_of_nonrep he])
  simp only [hEq,Finset.card_filter]
  rw [Finset.sum_comm,Nat.mul_comm]
  calc
    _ ≤ ∑ e ∈ K, (2:ℕ) := by
      apply Finset.sum_le_sum
      intro e _
      rw [← Finset.card_filter]
      calc
        _ ≤ ({G.cpt K (G.l e),G.cpt K (G.r e)} : Finset (Merge G K)).card :=
          card_le_card (by
            intro q h
            simp only [mem_filter,mem_univ,true_and] at h
            by_contra h'
            simp only [mem_insert,mem_singleton,not_or] at h'
            have ha : G.cpt K (G.l e) ≠ q := Ne.symm h'.1
            have hb : G.cpt K (G.r e) ≠ q := Ne.symm h'.2
            simp [mark,ha,hb] at h)
        _ ≤ 2 := (card_insert_le _ _).trans (by simp)
    _ = _ := by simp

private theorem Graph.class_bound {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (G : Graph α β) [Fintype (Classes G)] (hr : G.Robust 2)
    (hcard : Fintype.card α ≤ Fintype.card β) :
    let r := Fintype.card β - Fintype.card α
    if r = 0 then Fintype.card (Classes G) = 1
    else Fintype.card (Classes G) ≤ r + min (Fintype.card α) (2*r) := by
  classical
  let J := Fintype.card (Classes G)
  let r := Fintype.card β - Fintype.card α
  have ho (q : Classes G) : G.cls q.out = q := Quotient.out_eq q
  let emb : Classes G ↪ β := ⟨Quotient.out,fun q q' h => by
    have e := congrArg G.cls h
    simpa only [ho] using e⟩
  let K : Finset β := univ.map emb
  let L := Merge G K
  let : Fintype L := Fintype.ofFinite _
  let c := Fintype.card L
  have hK : K.card = J := by simp [K,J]
  have Jpos : 0 < J := by
    have : Nonempty (Classes G) := ⟨G.cls (Classical.choice ‹Nonempty β›)⟩
    exact Fintype.card_pos
  have bnd : J ≤ c + r := by
    have h := G.merge_bound K
    rw [hK] at h
    change Fintype.card α ≤ c + Fintype.card β - J at h
    have hp : 0 < Fintype.card α := by
      have : Nonempty α := ⟨G.l (Classical.choice ‹Nonempty β›)⟩
      exact Fintype.card_pos
    omega
  have bnd' : J ≤ Fintype.card α + r := by
    have h : J ≤ Fintype.card β := Fintype.card_le_of_surjective _ G.cls_surj
    omega
  have many (hc : 1 < c) : 3*c ≤ 2*J := by
    have hcut (q : L) : 3 ≤ (G.cut (fun v => mark q (G.cpt K v))).card := by
      let x (v : α) := mark q (G.cpt K v)
      change 3 ≤ (G.cut x).card
      have hnc : ¬ Mono x := by
        obtain ⟨q',hq'⟩ := Fintype.exists_ne_of_one_lt_card hc q
        obtain ⟨v,hv⟩ := G.cpt_surj K q
        obtain ⟨v',hv'⟩ := G.cpt_surj K q'
        intro h
        have h' := mono_alt.mp h v v'
        simp [x,mark,hv,hv',hq'] at h'
      have hsub : G.cut x ⊆ K := by
        intro e he
        by_contra hnot
        have h' := G.cpt_eq_of_nonrep hnot
        exact (Graph.mem_cut.mp he) (by simp only [x,h'])
      have htwo := hr x hnc
      by_contra hlt
      obtain ⟨e,f,hef,hE⟩ := card_eq_two.mp (show (G.cut x).card = 2 by omega)
      have he : e ∈ K := hsub (by simp [hE])
      have hf : f ∈ K := hsub (by simp [hE])
      obtain ⟨q₁,_,rfl⟩ := mem_map.mp he
      obtain ⟨q₂,_,rfl⟩ := mem_map.mp hf
      have hcls := G.cls_iff.mpr (Or.inr ⟨x,hE⟩)
      change G.cls q₁.out = G.cls q₂.out at hcls
      have hq : q₁ = q₂ := by simpa only [ho] using hcls
      exact hef (congrArg Quotient.out hq)
    have gg : (∑ _ : L, (3:ℕ)) ≤
        ∑ q : L, (G.cut (fun v => mark q (G.cpt K v))).card :=
      sum_le_sum (fun q _ => hcut q)
    have hh := gg.trans (G.sum_single_cuts K)
    simpa [c,hK,Nat.mul_comm] using hh
  change (if r = 0 then J = 1 else J ≤ r + min (Fintype.card α) (2*r))
  by_cases hzero : r = 0
  · rw [ite_eq_left hzero]
    by_cases hc : 1 < c
    · have hm := many hc
      omega
    · omega
  · rw [ite_eq_right hzero]
    have bnd₂ : J ≤ r + 2*r := by
      by_cases hc : 1 < c
      · have hm := many hc
        omega
      · omega
    by_cases ha : Fintype.card α ≤ 2*r
    · rw [min_eq_left ha]
      omega
    · rw [min_eq_right (by omega)]
      exact bnd₂

private def Planted {α β : Type} (x : α → Bool) (y : β → Bool) : Prop :=
  ∃ c : Bool, (∀ u, x u = c) ∧ (∀ u, y u = !c)

private noncomputable def wrong {α β : Type} (E : Finset (α × β))
    (x : α → Bool) (y : β → Bool) : Finset (α × β) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  E.filter (fun e => x e.1 = y e.2)

private theorem mem_wrong {α β : Type} {E : Finset (α × β)}
    {x : α → Bool} {y : β → Bool} {e : α × β} :
    e ∈ wrong E x y ↔ e ∈ E ∧ x e.1 = y e.2 := by
  simp [wrong]

private def Okay {α β : Type} [Fintype β] (E : Finset (α × β)) : Prop :=
  E.card = 2 * Fintype.card β ∧ ∀ x y, ¬ Planted x y → 2 ≤ (wrong E x y).card

private noncomputable def failSets {α β : Type} (E : Finset (α × β)) :
    Finset (Finset (α × β)) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  (E.powersetCard 2).filter (fun F => ∃ x y, ¬ Planted x y ∧
    ∀ e ∈ E \ F, x e.1 ≠ y e.2)

private def Fails {α β : Type} (E F : Finset (α × β)) : Prop :=
  ∃ x y, ¬ Planted x y ∧ wrong E x y ⊆ F

private theorem mem_failSets {α β : Type} {E F : Finset (α × β)} :
    F ∈ failSets E ↔ (F ⊆ E ∧ F.card = 2) ∧ Fails E F := by
  let : ∀ p : Prop, Decidable p := Classical.propDecidable
  simp only [failSets,mem_filter,mem_powersetCard,Fails]
  constructor
  · rintro ⟨hF,x,y,hn,hx⟩
    refine ⟨hF,x,y,hn,?_⟩
    intro e he
    obtain ⟨he,hm⟩ := mem_wrong.mp he
    by_contra hne
    exact hx e (mem_sdiff.mpr ⟨he,hne⟩) hm
  · rintro ⟨hF,x,y,hn,hx⟩
    refine ⟨hF,x,y,hn,?_⟩
    intro e he h
    exact (mem_sdiff.mp he).2 (hx (mem_wrong.mpr ⟨(mem_sdiff.mp he).1,h⟩))

private def Graph.inc {α β : Type} (G : Graph α β) (q : Bool × β) : α × β :=
  (if q.1 then G.r q.2 else G.l q.2,q.2)

private theorem Graph.inc_inj {α β : Type} {G : Graph α β} (h : G.Loopless) :
    Function.Injective G.inc := by
  rintro ⟨s,e⟩ ⟨t,f⟩ hh
  have he : e = f := congrArg Prod.snd hh
  subst f
  have ht := congrArg Prod.fst hh
  cases s <;> cases t <;> simp [Graph.inc,h e,Ne.symm (h e)] at ht ⊢

private def Graph.incEmb {α β : Type} (G : Graph α β) (h : G.Loopless) : Bool × β ↪ α × β :=
  ⟨G.inc,G.inc_inj h⟩

private def Graph.incs {α β : Type} [Fintype β] (G : Graph α β) (h : G.Loopless) :
    Finset (α × β) := univ.map (G.incEmb h)

private theorem Graph.in_mem {α β : Type} [Fintype β] {G : Graph α β} {h : G.Loopless}
    (p : Bool × β) : G.inc p ∈ G.incs h :=
  mem_map.mpr ⟨p,mem_univ _,rfl⟩

private theorem Graph.mem_incs {α β : Type} [Fintype β] {G : Graph α β} {h : G.Loopless}
    {a : α × β} : a ∈ G.incs h ↔ ∃ p, G.inc p = a := by
  simp [Graph.incs,Graph.incEmb]

private theorem Graph.incs_card {α β : Type} [Fintype β] (G : Graph α β) (h : G.Loopless) :
    (G.incs h).card = 2 * Fintype.card β := by
  simp [Graph.incs]

private noncomputable def nbs {α β : Type} [Fintype α] (E : Finset (α × β)) (e : β) : Finset α := by
  classical
  exact univ.filter (fun u => (u,e) ∈ E)

private theorem mem_nbs {α β : Type} [Fintype α] {E : Finset (α × β)} {e : β} {u : α} :
    u ∈ nbs E e ↔ (u,e) ∈ E := by simp [nbs]

private theorem nbs_fiber {α β : Type} [Fintype α] (E : Finset (α × β)) (e : β) :
    letI := Classical.decEq β
    (E.filter (fun p => p.2 = e)).card = (nbs E e).card := by
  classical
  let i : α ↪ α × β := ⟨fun u => (u,e), fun u v h => congrArg Prod.fst h⟩
  have hi : E.filter (fun p => p.2 = e) = (nbs E e).map i := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      exact mem_map.mpr ⟨p.1,mem_nbs.mpr (by simpa only [← he,Prod.eta] using hp),Prod.ext rfl he.symm⟩
    · intro hp
      obtain ⟨u,hu,hp⟩ := mem_map.mp hp
      have ha : (u,e)=p := hp
      subst p
      exact mem_filter.mpr ⟨mem_nbs.mp hu,rfl⟩
  have h : (E.filter (fun p => p.2 = e)).card = (nbs E e).card := by rw [hi,card_map]
  exact h

private theorem nbs_two {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    {E : Finset (α × β)} (hE : Okay E) (e : β) : (nbs E e).card = 2 := by
  classical
  have hmin (t : β) : 2 ≤ (nbs E t).card := by
    let x : α → Bool := fun _ => false
    let y (v : β) := ! mark t v
    have hn : ¬ Planted x y := by
      rintro ⟨c,hx,hy⟩
      have hc : false = c := hx (Classical.choice ‹Nonempty α›)
      have ht := hy t
      simp [y,mark, ← hc] at ht
    have hh := hE.2 x y hn
    have heq : wrong E x y = E.filter (fun p => p.2=t) := by
      ext p
      rw [mem_wrong,mem_filter]
      by_cases h : p.2=t <;> simp [h,x,y,mark]
    rw [heq,nbs_fiber] at hh
    exact hh
  have hsum : (∑ t : β, (nbs E t).card) = E.card := by
    have h := card_eq_sum_card_fiberwise (s := E) (t := (univ : Finset β))
      (f := Prod.snd) (fun p _ => mem_univ p.2)
    rw [h]
    exact sum_congr rfl (fun t _ => (nbs_fiber E t).symm)
  by_contra hn
  have hlt : 2 < (nbs E e).card := lt_of_le_of_ne (hmin e) (Ne.symm hn)
  have h := Finset.sum_lt_sum (f := fun _ : β => 2) (g := fun t => (nbs E t).card)
    (fun t _ => hmin t) ⟨e,mem_univ _,hlt⟩
  rw [hsum,hE.1] at h
  simp [Nat.mul_comm] at h

private theorem represent_incs {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    {E : Finset (α × β)} (hE : Okay E) :
    ∃ (G : Graph α β) (h : G.Loopless), E = G.incs h := by
  classical
  choose l r hn he using fun e => card_eq_two.mp (nbs_two hE e)
  let G : Graph α β := ⟨l,r⟩
  have hG : G.Loopless := hn
  refine ⟨G,hG,?_⟩
  ext p
  rw [Graph.mem_incs]
  constructor
  · intro hp
    have hm : p.1 ∈ nbs E p.2 := mem_nbs.mpr hp
    rw [he] at hm
    rcases mem_insert.mp hm with h | h
    · exact ⟨(false,p.2),Prod.ext h.symm rfl⟩
    · exact ⟨(true,p.2),Prod.ext (mem_singleton.mp h).symm rfl⟩
  · rintro ⟨⟨s,e⟩,rfl⟩
    apply (mem_nbs (E := E) (e := e)).mp
    rw [he]
    cases s <;> simp [G]

private theorem bool_cover : ∀ a b z : Bool, a ≠ b → a = z ∨ b = z := by decide +kernel
private theorem bool_vs_not : ∀ a b : Bool, a = !b ↔ a ≠ b := by decide +kernel
private theorem bool_neg_other : ∀ a b : Bool, a ≠ !b ↔ a = b := by decide +kernel

private theorem Graph.cut_image {α β : Type} [Fintype β] {G : Graph α β} {h : G.Loopless}
    (x : α → Bool) (y : β → Bool) :
    letI := Classical.decEq β
    G.cut x ⊆ (wrong (G.incs h) x y).image Prod.snd := by
  classical
  intro m hm
  have hx := Graph.mem_cut.mp hm
  rcases bool_cover _ _ (y m) hx with ha | ha
  · apply mem_image.mpr
    exact ⟨G.inc (false,m),mem_wrong.mpr ⟨G.in_mem _,ha⟩,rfl⟩
  · apply mem_image.mpr
    exact ⟨G.inc (true,m),mem_wrong.mpr ⟨G.in_mem _,ha⟩,rfl⟩

private theorem Graph.incs_ok {α β : Type} [Fintype β] {G : Graph α β}
    (h : G.Loopless) (hr : G.Robust 2) : Okay (G.incs h) := by
  classical
  refine ⟨G.incs_card h,?_⟩
  intro x y hp
  by_cases hc : Mono x
  · obtain ⟨c,hc⟩ := hc
    have he : ∃ e, y e = c := by
      by_contra he
      push Not at he
      exact hp ⟨c,hc,fun e => (bool_vs_not _ _).mpr (he e)⟩
    obtain ⟨e,he⟩ := he
    let p := G.inc (false,e)
    let q := G.inc (true,e)
    have hn : p ≠ q := fun H => by
      have := congrArg Prod.fst (G.inc_inj h H)
      simp at this
    have hsub : ({p,q} : Finset _) ⊆ wrong (G.incs h) x y := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_wrong.mpr ⟨G.in_mem _,(hc _).trans he.symm⟩
      · rw [mem_singleton.mp hv]
        exact mem_wrong.mpr ⟨G.in_mem _,(hc _).trans he.symm⟩
    simpa [card_pair hn] using card_le_card hsub
  · exact (hr x hc).trans ((card_le_card (G.cut_image (h := h) x y)).trans card_image_le)

private theorem Graph.robust_of_ok {α β : Type} [Fintype β] {G : Graph α β}
    {h : G.Loopless} (hE : Okay (G.incs h)) : G.Robust 2 := by
  classical
  intro x hx
  let y (e : β) := !x (G.l e)
  let eb : β ↪ α × β := ⟨fun e => G.inc (true,e),fun e f hf => congrArg Prod.snd hf⟩
  have hsub : wrong (G.incs h) x y ⊆ (G.cut x).map eb := by
    intro p hp
    obtain ⟨hp,hw⟩ := mem_wrong.mp hp
    obtain ⟨⟨s,e⟩,rfl⟩ := Graph.mem_incs.mp hp
    cases s
    · have h₁ : x (G.l e) = !x (G.l e) := hw
      cases he : x (G.l e) <;> simp [he] at h₁
    · have hv : x (G.r e) ≠ x (G.l e) := (bool_vs_not _ _).mp hw
      exact mem_map.mpr ⟨e,Graph.mem_cut.mpr hv.symm,rfl⟩
  have hnp : ¬ Planted x y := fun ⟨c,hc,_⟩ => hx ⟨c,hc⟩
  have hh := (hE.2 x y hnp).trans (card_le_card hsub)
  rwa [card_map] at hh

private theorem flags_differ : ∀ a b c : Bool, a ≠ b → c = a ∨ c = b := by decide +kernel

private theorem Graph.match_inc {α β : Type} {G : Graph α β} {x : α → Bool}
    {p q : Bool × β} (he : q.2 = p.2) (hn : x (G.l p.2) ≠ x (G.r p.2))
    (hq : x (G.inc q).1 = x (G.inc p).1) : q = p := by
  obtain ⟨u,e⟩ := p
  obtain ⟨v,f⟩ := q
  change f=e at he
  subst f
  cases u <;> cases v <;> simp [Graph.inc,hn,Ne.symm hn] at hq ⊢

private theorem Graph.fail_pair {α β : Type} [Fintype β] [Nonempty α] [DecidableEq (α × β)]
    {G : Graph α β} {h : G.Loopless} (hr : G.Robust 2) {p q : Bool × β} (hn : p ≠ q) :
    Fails (G.incs h) {G.inc p,G.inc q} ↔ G.Together p.2 q.2 := by
  classical
  let E := G.incs h
  by_cases he : p.2=q.2
  · constructor
    · exact fun _ => Or.inl he
    · intro _
      let x : α → Bool := fun _ => false
      let y (e : β) := ! mark p.2 e
      have hp : ¬ Planted x y := by
        rintro ⟨c,ha,hb⟩
        have hc : false = c := ha (Classical.choice ‹Nonempty α›)
        have hh := hb p.2
        simp [← hc,mark,y] at hh
      refine ⟨x,y,hp,?_⟩
      intro a ha
      obtain ⟨hm,hw⟩ := mem_wrong.mp ha
      obtain ⟨z,rfl⟩ := Graph.mem_incs.mp hm
      have hz : z.2 = p.2 := by
        change false = y z.2 at hw
        by_contra hh
        simp [y,mark,hh] at hw
      have hne : p.1 ≠ q.1 := fun hh => hn (Prod.ext hh he)
      rcases flags_differ p.1 q.1 z.1 hne with hf | hf
      · have hh : z = p := Prod.ext hf hz
        simp [hh]
      · have hh : z = q := Prod.ext hf (hz.trans he)
        simp [hh]
  · constructor
    · rintro ⟨x,y,hnp,hsub⟩
      have hx : ¬ Mono x := by
        rintro ⟨c,hc⟩
        have hey : ∃ e, y e = c := by
          by_contra h'
          push Not at h'
          exact hnp ⟨c,hc,fun e => (bool_vs_not _ _).mpr (h' e)⟩
        obtain ⟨e,hey⟩ := hey
        have hf : G.inc (false,e) ∈ ({G.inc p,G.inc q} : Finset _) :=
          hsub (mem_wrong.mpr ⟨G.in_mem (false,e),(hc _).trans hey.symm⟩)
        have ht : G.inc (true,e) ∈ ({G.inc p,G.inc q} : Finset _) :=
          hsub (mem_wrong.mpr ⟨G.in_mem (true,e),(hc _).trans hey.symm⟩)
        simp only [mem_insert,mem_singleton] at hf ht
        rcases hf with h₁ | h₁ <;> rcases ht with h₂ | h₂
        · have hbad := congrArg Prod.fst (G.inc_inj h (h₁.trans h₂.symm))
          simp at hbad
        · exact he ((congrArg Prod.snd h₁).symm.trans (congrArg Prod.snd h₂))
        · exact he ((congrArg Prod.snd h₂).symm.trans (congrArg Prod.snd h₁))
        · have hbad := congrArg Prod.fst (G.inc_inj h (h₁.trans h₂.symm))
          simp at hbad
      have hcut : G.cut x ⊆ {p.2,q.2} := by
        intro e hm
        obtain ⟨u,hu,rfl⟩ := mem_image.mp (G.cut_image (h := h) x y hm)
        rcases mem_insert.mp (hsub hu) with h₁ | h₂
        · exact mem_insert.mpr (Or.inl (congrArg Prod.snd h₁))
        · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (congrArg Prod.snd (mem_singleton.mp h₂))))
      exact Or.inr ⟨x,eq_of_subset_of_card_le hcut (by rw [card_pair he]; exact hr x hx)⟩
    · rintro (hbad | ⟨x,hx⟩)
      · exact (he hbad).elim
      let y (e : β) :=
        if e = p.2 then x (G.inc p).1
        else if e = q.2 then x (G.inc q).1 else !x (G.l e)
      have hp : x (G.l p.2) ≠ x (G.r p.2) := Graph.mem_cut.mp (by simp [hx])
      have hq : x (G.l q.2) ≠ x (G.r q.2) := Graph.mem_cut.mp (by simp [hx])
      refine ⟨x,y,fun ⟨c,hc,_⟩ => hp ((hc _).trans (hc _).symm),?_⟩
      intro a ha
      obtain ⟨hm,hw⟩ := mem_wrong.mp ha
      obtain ⟨z,rfl⟩ := Graph.mem_incs.mp hm
      change x (G.inc z).1 = y z.2 at hw
      by_cases hp' : z.2 = p.2
      · have hz := G.match_inc hp' hp (by simpa [y,hp'] using hw)
        simp [hz]
      by_cases hq' : z.2 = q.2
      · have hz := G.match_inc hq' hq (by dsimp only [y] at hw; rwa [ite_eq_right hp',ite_eq_left hq'] at hw)
        simp [hz]
      have hn' : z.2 ∉ G.cut x := by simp [hx,hp',hq']
      have hn'' : x (G.l z.2) = x (G.r z.2) := by
        by_contra hb
        exact hn' (Graph.mem_cut.mpr hb)
      have hy : x (G.inc z).1 = x (G.l z.2) := by
        obtain ⟨s,e⟩ := z
        cases s <;> simp [Graph.inc, ← hn'']
      simp [y,hp',hq',hy] at hw

private noncomputable def fiber {β κ : Type} [Fintype β] (label : β → κ) (c : κ) : Finset β := by
  classical
  exact univ.filter (fun e => label e = c)

private theorem mem_fiber {β κ : Type} [Fintype β] {label : β → κ} {c : κ} {e : β} :
    e ∈ fiber label c ↔ label e = c := by
  simp [fiber]

private theorem fiber_total {β κ : Type} [Fintype β] [Fintype κ] (label : β → κ) :
    (∑ c : κ, (fiber label c).card) = Fintype.card β := by
  classical
  exact (card_eq_sum_card_fiberwise (f := label) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)).symm

private noncomputable def bucket {α β κ : Type} (E : Finset (α × β))
    (label : β → κ) (c : κ) : Finset (α × β) := by
  classical
  exact E.filter (fun p => label p.2 = c)

private theorem mem_bucket {α β κ : Type} {E : Finset (α × β)} {label : β → κ} {c : κ}
    {p : α × β} : p ∈ bucket E label c ↔ p ∈ E ∧ label p.2 = c := by
  simp [bucket]

private theorem Graph.bucket_size {α β κ : Type} [Fintype β] (G : Graph α β)
    (h : G.Loopless) (label : β → κ) (c : κ) :
    (bucket (G.incs h) label c).card = 2 * (fiber label c).card := by
  classical
  have he : bucket (G.incs h) label c =
      ((univ : Finset Bool) ×ˢ (fiber label c)).map (G.incEmb h) := by
    ext p
    rw [mem_bucket]
    constructor
    · rintro ⟨hp,hl⟩
      obtain ⟨q,rfl⟩ := Graph.mem_incs.mp hp
      exact mem_map.mpr ⟨q,mem_product.mpr ⟨mem_univ _,mem_fiber.mpr hl⟩,rfl⟩
    · intro hp
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
      exact ⟨G.in_mem _,mem_fiber.mp (mem_product.mp hq).2⟩
  rw [he,card_map,card_product]
  simp

private theorem Graph.count_failures {α β κ : Type} [Nonempty α] [Fintype β] [Fintype κ]
    {G : Graph α β} (h : G.Loopless) (hr : G.Robust 2) (label : β → κ)
    (hl : ∀ e f, G.Together e f ↔ label e = label f) :
    (failSets (G.incs h)).card = ∑ c : κ, Nat.choose (2 * (fiber label c).card) 2 := by
  classical
  let E := G.incs h
  let B (c : κ) := (bucket E label c).powersetCard 2
  have disj : (↑(univ : Finset κ) : Set κ).PairwiseDisjoint B := by
    intro c _ d _ hn
    apply Finset.disjoint_left.mpr
    intro F hc hd
    obtain ⟨hc₁,hc₂⟩ := mem_powersetCard.mp hc
    obtain ⟨hd₁,_⟩ := mem_powersetCard.mp hd
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < F.card by omega)
    exact hn ((mem_bucket.mp (hc₁ hp)).2.symm.trans (mem_bucket.mp (hd₁ hp)).2)
  have paired (p q : α × β) (hp : p ∈ E) (hq : q ∈ E) (hn : p ≠ q) :
      Fails E {p,q} ↔ label p.2 = label q.2 := by
    obtain ⟨u,rfl⟩ := Graph.mem_incs.mp hp
    obtain ⟨v,rfl⟩ := Graph.mem_incs.mp hq
    exact (G.fail_pair (h := h) hr (fun h' => hn (congrArg _ h'))).trans (hl _ _)
  have eq : failSets E = (univ : Finset κ).biUnion B := by
    ext F
    rw [mem_failSets,mem_biUnion]
    constructor
    · rintro ⟨⟨hs,hc⟩,hb⟩
      obtain ⟨p,q,hne,rfl⟩ := card_eq_two.mp hc
      have hp : p ∈ E := hs (by simp)
      have hq : q ∈ E := hs (by simp)
      have hlabel := (paired p q hp hq hne).mp hb
      refine ⟨label p.2, mem_univ _, mem_powersetCard.mpr ⟨?_,hc⟩⟩
      intro e he
      rcases mem_insert.mp he with rfl | he
      · exact mem_bucket.mpr ⟨hp,rfl⟩
      · rw [mem_singleton.mp he]
        exact mem_bucket.mpr ⟨hq,hlabel.symm⟩
    · rintro ⟨c,_,hm⟩
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hm
      have ha : F ⊆ E := fun p hp => (mem_bucket.mp (hs hp)).1
      refine ⟨⟨ha,hc⟩,?_⟩
      obtain ⟨p,q,hne,rfl⟩ := card_eq_two.mp hc
      have hp := mem_bucket.mp (hs (show p ∈ ({p,q} : Finset _) by simp))
      have hq := mem_bucket.mp (hs (show q ∈ ({p,q} : Finset _) by simp))
      exact (paired p q hp.1 hq.1 hne).mpr (hp.2.trans hq.2.symm)
  rw [eq,card_biUnion disj]
  apply sum_congr rfl
  intro c _
  change ((bucket E label c).powersetCard 2).card = _
  rw [card_powersetCard,G.bucket_size]

private def cost (t : ℕ) : ℕ := Nat.choose (2*t) 2

private theorem cost_poly (t : ℕ) : (cost t : ℤ) = 2 * (t : ℤ)^2 - t := by
  have h : cost t = t * (2*t - 1) := by
    unfold cost
    rw [Nat.choose_two_right,mul_assoc]
    omega
  rw [h]
  by_cases ht : t = 0
  · simp [ht]
  · rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_mul]
    norm_num
    ring

private theorem balanced_lb {κ : Type} [Fintype κ] (t : κ → ℕ) (b J : ℕ)
    (hb : ∑ c, t c = b) (hJ : Fintype.card κ ≤ J) (hpos : 0 < J) :
    let s := b / J
    let v := b % J
    (J-v) * cost s + v * cost (s+1) ≤ ∑ c, cost (t c) := by
  classical
  let s := b / J
  let v := b % J
  let p : ℤ := 4 * (s : ℤ) + 1
  let q : ℤ := 2 * (s : ℤ)^2 + 2 * (s : ℤ)
  have hq : 0 ≤ q := by positivity
  have point (u : ℕ) : p * (u : ℤ) - q ≤ cost u := by
    have h₀ : 0 ≤ ((u : ℤ) - s) * ((u : ℤ) - s - 1) := by
      by_cases hu : u ≤ s
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    rw [cost_poly]
    dsimp only [p,q]
    nlinarith
  have sum := sum_le_sum (s := (univ : Finset κ)) (fun c _ => point (t c))
  rw [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, hb] at sum
  simp only [sum_const,card_univ,nsmul_eq_mul] at sum
  have hc : (Fintype.card κ : ℤ) ≤ J := by exact_mod_cast hJ
  have hbound : p * (b : ℤ) - (J : ℤ)*q ≤ (∑ c : κ, (cost (t c) : ℤ)) :=
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hc hq) _).trans sum
  have hvs : v ≤ J := (Nat.mod_lt _ hpos).le
  have hvb : (b : ℤ) = s * (J : ℤ) + v := by
    exact_mod_cast (by simpa [s,v,Nat.mul_comm] using (Nat.div_add_mod b J).symm :
      (b : ℕ) = s * J + v)
  have heq : ((↑((J-v) * cost s + v * cost (s+1)) : ℤ)) =
      p*(b : ℤ) - (J : ℤ)*q := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hvs,cost_poly,cost_poly,hvb]
    push_cast
    dsimp only [p,q]
    ring
  rw [← heq, ← Nat.cast_sum] at hbound
  exact_mod_cast hbound

private noncomputable def target (a b : ℕ) : ℕ :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let r := b-a
  let J := r + min a (2*r)
  let s := b/J
  let v := b%J
  if a = b then cost a else (J-v) * cost s + v * cost (s+1)

private theorem lower_bound {a b : ℕ} (ha : 2 ≤ a) (hb : a ≤ b)
    (E : Finset (Fin a × Fin b)) (hE : Okay E) : target a b ≤ (failSets E).card := by
  classical
  have : Nonempty (Fin a) := ⟨⟨0,by omega⟩⟩
  have : Nonempty (Fin b) := ⟨⟨0,by omega⟩⟩
  obtain ⟨G,hG,rfl⟩ := represent_incs hE
  let : Fintype (Classes G) := Fintype.ofFinite _
  have hr := G.robust_of_ok hE
  have cap := G.class_bound hr (by simpa using hb)
  have total := fiber_total G.cls
  rw [G.count_failures hG hr G.cls (fun _ _ => Graph.cls_iff.symm)]
  change target a b ≤ ∑ c : Classes G, cost (fiber G.cls c).card
  by_cases he : a = b
  · subst b
    simp only [Fintype.card_fin,Nat.sub_self] at cap
    obtain ⟨q,hq⟩ := card_eq_one.mp (show (univ : Finset (Classes G)).card = 1 by simpa using cap)
    have H (e : Fin a) : G.cls e = q := by
      rw [← mem_singleton, ← hq]
      exact mem_univ _
    have hf : fiber G.cls q = univ := by
      ext e
      simp [mem_fiber,H]
    simp [target,hq,hf]
  · let r := b-a
    let J := r + min a (2*r)
    have hz : r ≠ 0 := by omega
    have hcap : Fintype.card (Classes G) ≤ J := by simpa [Fintype.card_fin, ← show r = b-a from rfl,hz,J] using cap
    have hp : 0 < J := by unfold J; omega
    have H := balanced_lb (fun c => (fiber G.cls c).card) b J (by simpa using total) hcap hp
    simpa [target,he,r,J] using H

private def Graph.rename {α β α' β' : Type} (G : Graph α β)
    (a : α ≃ α') (b : β ≃ β') : Graph α' β' where
  l e := a (G.l (b.symm e))
  r e := a (G.r (b.symm e))

private theorem Graph.rename_loopless {α β α' β' : Type} {G : Graph α β}
    (h : G.Loopless) (a : α ≃ α') (b : β ≃ β') : (G.rename a b).Loopless := by
  intro e
  exact fun H => h _ (a.injective H)

private theorem Graph.rename_cut {α β α' β' : Type} [Fintype β] [Fintype β']
    (G : Graph α β) (a : α ≃ α') (b : β ≃ β') (x : α' → Bool) :
    (G.rename a b).cut x = (G.cut (x ∘ a)).map b.toEmbedding := by
  ext e
  rw [Graph.mem_cut,mem_map]
  constructor
  · intro he
    exact ⟨b.symm e,Graph.mem_cut.mpr he,b.apply_symm_apply e⟩
  · rintro ⟨f,hf,rfl⟩
    simpa only [Equiv.coe_toEmbedding,Graph.rename,b.symm_apply_apply,Function.comp_apply]
      using Graph.mem_cut.mp hf

private theorem Graph.rename_robust {α β α' β' : Type} [Fintype β] [Fintype β']
    {G : Graph α β} {k : ℕ} (h : G.Robust k) (a : α ≃ α') (b : β ≃ β') :
    (G.rename a b).Robust k := by
  intro x hx
  rw [Graph.rename_cut,card_map]
  refine h _ (fun ⟨c,hc⟩ => hx ⟨c,fun u => ?_⟩)
  simpa only [Function.comp_apply,a.apply_symm_apply] using hc (a.symm u)

private theorem Graph.rename_classes {α β α' β' : Type} [Fintype β] [Fintype β']
    (G : Graph α β) (a : α ≃ α') (b : β ≃ β') (e f : β') :
    (G.rename a b).Together e f ↔ G.Together (b.symm e) (b.symm f) := by
  classical
  constructor
  · rintro (he | ⟨x,hx⟩)
    · exact Or.inl (congrArg _ he)
    · refine Or.inr ⟨x ∘ a,?_⟩
      rw [G.rename_cut a b x] at hx
      have heq : ({b.symm e,b.symm f} : Finset β).map b.toEmbedding =
          ({e,f} : Finset β') := by simp
      exact Finset.map_injective _ (hx.trans heq.symm)
  · rintro (he | ⟨x,hx⟩)
    · exact Or.inl (b.symm.injective he)
    · refine Or.inr ⟨x ∘ a.symm,?_⟩
      rw [G.rename_cut]
      have hcomp : (x ∘ a.symm) ∘ a = x := by funext u; simp
      rw [hcomp,hx]
      simp

private noncomputable def bud {β κ : Type} (l : κ ↪ β) (e : β) : Option κ := by
  classical
  exact if h : ∃ i, l i = e then some h.choose else none

private theorem bud_on {β κ : Type} (l : κ ↪ β) (i : κ) : bud l (l i) = some i := by
  classical
  have he : ∃ j, l j = l i := ⟨i,rfl⟩
  rw [bud,dite_eq_left he]
  exact congrArg some (l.injective he.choose_spec)

private theorem bud_eq {β κ : Type} {l : κ ↪ β} {e : β} {i : κ}
    (hi : bud l e = some i) : l i = e := by
  classical
  by_cases he : ∃ j, l j = e
  · rw [bud,dite_eq_left he] at hi
    rw [← Option.some.inj hi]
    exact he.choose_spec
  · simp [bud,he] at hi

private noncomputable def Graph.grow {α β κ : Type} (G : Graph α β) (l : κ ↪ β)
    (u v : α ⊕ κ) : Graph (α ⊕ κ) (β ⊕ (κ ⊕ Unit)) where
  l
    | .inl e => .inl (G.l e)
    | .inr (.inl i) => .inr i
    | .inr (.inr _) => u
  r
    | .inl e => match bud l e with
      | none => .inl (G.r e)
      | some i => .inr i
    | .inr (.inl i) => .inl (G.r (l i))
    | .inr (.inr _) => v

private theorem Graph.grow_loopless {α β κ : Type} {G : Graph α β} (hG : G.Loopless)
    (l : κ ↪ β) {u v : α ⊕ κ} (hu : u ≠ v) : (G.grow l u v).Loopless := by
  rintro (e | i | z)
  · cases he : bud l e <;> simp [Graph.grow,he,hG e]
  · simp [Graph.grow]
  · exact hu

private theorem Graph.grow_robust {α β κ : Type} [Fintype β] [Fintype κ] [Nonempty β]
    {G : Graph α β} (hr : G.Robust 3) (l : κ ↪ β) (u v : α ⊕ κ)
    (hm : ∀ (x : α ⊕ κ → Bool) c, (∀ a, x (.inl a) = c) → ¬ Mono x →
      ∃ i, x (.inr i) ≠ c ∧ (x u ≠ x v ∨ ∃ j, j ≠ i ∧ x (.inr j) ≠ c)) :
    (G.grow l u v).Robust 3 := by
  classical
  let Q := G.grow l u v
  intro x hx
  let y (a : α) := x (.inl a)
  by_cases hy : Mono y
  · obtain ⟨c,hc⟩ := hy
    obtain ⟨i,hi,hxv⟩ := hm x c hc hx
    have h₁ (j : κ) (hj : x (.inr j) ≠ c) : Sum.inl (l j) ∈ Q.cut x := by
      apply Graph.mem_cut.mpr
      simpa [Q,Graph.grow,bud_on,show x (.inl (G.l (l j))) = c from hc _] using Ne.symm hj
    have h₂ (j : κ) (hj : x (.inr j) ≠ c) : Sum.inr (Sum.inl j) ∈ Q.cut x := by
      apply Graph.mem_cut.mpr
      simpa [Q,Graph.grow,show x (.inl (G.r (l j))) = c from hc _] using hj
    have triple (a b c : β ⊕ (κ ⊕ Unit))
        (ha : a ∈ Q.cut x) (hb : b ∈ Q.cut x) (hc : c ∈ Q.cut x)
        (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ (Q.cut x).card := by
      have h : ({a,b,c} : Finset _) ⊆ Q.cut x := by
        intro e he
        simp only [mem_insert,mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> assumption
      have hh := card_le_card h
      have ha' : a ∉ ({b,c} : Finset _) := by simp [hab,hac]
      rw [card_insert_of_notMem ha',card_pair hbc] at hh
      exact hh
    rcases hxv with hv | ⟨j,hji,hj⟩
    · exact triple _ _ (Sum.inr (Sum.inr ())) (h₁ i hi) (h₂ i hi) (Graph.mem_cut.mpr hv)
        (by simp) (by simp) (by simp)
    · exact triple _ _ _ (h₁ i hi) (h₂ i hi) (h₁ j hj)
        (by simp) (fun h => hji (l.injective (Sum.inl.inj h)).symm) (by simp)
  · let parent : β ⊕ (κ ⊕ Unit) → β
      | .inl e => e
      | .inr (.inl i) => l i
      | .inr (.inr _) => Classical.choice ‹Nonempty β›
    have H : G.cut y ⊆ (Q.cut x).image parent := by
      intro e he
      have hc : x (.inl (G.l e)) ≠ x (.inl (G.r e)) := Graph.mem_cut.mp he
      cases hbud : bud l e with
      | none =>
        exact mem_image.mpr ⟨Sum.inl e,Graph.mem_cut.mpr (by simpa [Q,Graph.grow,hbud] using hc),rfl⟩
      | some i =>
        have hil : l i = e := bud_eq hbud
        by_cases h₁ : x (.inl (G.l e)) ≠ x (.inr i)
        · exact mem_image.mpr ⟨Sum.inl e,Graph.mem_cut.mpr (by simpa [Q,Graph.grow,hbud] using h₁),rfl⟩
        · have h₂ : x (.inr i) ≠ x (.inl (G.r (l i))) := by
            rw [hil, ← not_ne_iff.mp h₁]
            exact hc
          exact mem_image.mpr ⟨Sum.inr (Sum.inl i),Graph.mem_cut.mpr h₂,hil⟩
    exact (hr y hy).trans ((card_le_card H).trans card_image_le)

private theorem grow_even_exists {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    {G : Graph α β} (hl : G.Loopless) (hr : G.Robust 3)
    (l : Bool ↪ β) :
    ∃ H : Graph (α ⊕ Bool) (β ⊕ (Bool ⊕ Unit)), H.Loopless ∧ H.Robust 3 := by
  refine ⟨G.grow l (Sum.inr false) (Sum.inr true), G.grow_loopless hl l (by simp), ?_⟩
  apply G.grow_robust hr
  intro x c hc hm
  have hex : ∃ i : Bool, x (.inr i) ≠ c := by
    by_contra h
    push Not at h
    apply hm
    refine ⟨c,?_⟩
    rintro (a | i)
    · exact hc a
    · exact h i
  obtain ⟨i,hi⟩ := hex
  refine ⟨i,hi,?_⟩
  by_cases h₁ : x (Sum.inr false) = x (Sum.inr true)
  · right
    refine ⟨!i,by cases i <;> decide +kernel,?_⟩
    cases i
    · exact h₁ ▸ hi
    · exact h₁.symm ▸ hi
  · exact Or.inl h₁

private theorem grow_odd_exists {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    {G : Graph α β} (hl : G.Loopless) (hr : G.Robust 3) (e : β) :
    ∃ H : Graph (α ⊕ Unit) (β ⊕ (Unit ⊕ Unit)), H.Loopless ∧ H.Robust 3 := by
  let i : Unit ↪ β := ⟨fun _ => e,fun _ _ _ => Subsingleton.elim _ _⟩
  refine ⟨G.grow i (Sum.inr ()) (Sum.inl (G.l e)),G.grow_loopless hl i (by simp),?_⟩
  apply G.grow_robust hr
  intro x c hc hm
  have hd : x (.inr ()) ≠ c := by
    intro he
    apply hm
    refine ⟨c,?_⟩
    rintro (a | ⟨⟩)
    · exact hc a
    · exact he
  exact ⟨(),hd,Or.inl (fun e' => hd (e'.trans (hc _)))⟩

private theorem core_even (r : ℕ) (hr : 0 < r) :
    ∃ G : Graph (Fin (2*r)) (Fin (3*r)), G.Loopless ∧ G.Robust 3 := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : r = 0
    · subst r
      let G : Graph (Fin 2) (Fin 3) := ⟨fun _ => 0,fun _ => 1⟩
      refine ⟨G,fun _ => show (0 : Fin 2) ≠ 1 from by decide +kernel,?_⟩
      intro x hx
      have hdiff : x 0 ≠ x 1 := by
        intro he
        apply hx
        refine ⟨x 0,fun u => ?_⟩
        fin_cases u
        · rfl
        · exact he.symm
      have hcu : G.cut x = univ := by
        ext e
        simp [Graph.mem_cut,G,hdiff]
      simp [hcu]
    · have hr' : 0 < r := by omega
      have : Nonempty (Fin (3*r)) := ⟨⟨0,by omega⟩⟩
      obtain ⟨G,hG,qG⟩ := ih hr'
      let i : Bool ↪ Fin (3*r) := ⟨fun s => ⟨s.toNat,by cases s <;> simp <;> omega⟩,
        fun s t h => by cases s <;> cases t <;> simp_all⟩
      obtain ⟨H,hH,qH⟩ := grow_even_exists hG qG i
      let ae : Fin (2*r) ⊕ Bool ≃ Fin (2*(r+1)) :=
        Fintype.equivOfCardEq (by simp; omega)
      let be : Fin (3*r) ⊕ (Bool ⊕ Unit) ≃ Fin (3*(r+1)) :=
        Fintype.equivOfCardEq (by simp; omega)
      exact ⟨H.rename ae be,H.rename_loopless hH ae be,H.rename_robust qH ae be⟩

private theorem core_min (k : ℕ) (hk : 2 ≤ k) :
    ∃ G : Graph (Fin k) (Fin (k+(k+1)/2)), G.Loopless ∧ G.Robust 3 := by
  let r := k/2
  have hr : 0 < r := by omega
  obtain ⟨G,hG,qG⟩ := core_even r hr
  by_cases h : k = 2*r
  · let e₁ : Fin (2*r) ≃ Fin k := finCongr h.symm
    let e₂ : Fin (3*r) ≃ Fin (k+(k+1)/2) := finCongr (by omega)
    exact ⟨G.rename e₁ e₂,G.rename_loopless hG e₁ e₂,G.rename_robust qG e₁ e₂⟩
  · have h' : k = 2*r+1 := by omega
    have : Nonempty (Fin (3*r)) := ⟨⟨0,by omega⟩⟩
    obtain ⟨H,hH,qH⟩ := grow_odd_exists hG qG (⟨0,by omega⟩ : Fin (3*r))
    let e₁ : Fin (2*r) ⊕ Unit ≃ Fin k := Fintype.equivOfCardEq (by simp; omega)
    let e₂ : Fin (3*r) ⊕ (Unit ⊕ Unit) ≃ Fin (k+(k+1)/2) :=
      Fintype.equivOfCardEq (by simp; omega)
    exact ⟨H.rename e₁ e₂,H.rename_loopless hH e₁ e₂,H.rename_robust qH e₁ e₂⟩

private theorem core_exists (k r : ℕ) (hk : 2 ≤ k) (hr : k ≤ 2*r) :
    ∃ G : Graph (Fin k) (Fin (k+r)), G.Loopless ∧ G.Robust 3 := by
  classical
  let j := k+(k+1)/2
  obtain ⟨G,hG,qG⟩ := core_min k hk
  have hj : 0 < j := by unfold j; omega
  have hjr : j ≤ k+r := by unfold j; omega
  let f (i : Fin (k+r)) : Fin j := ⟨i.val % j,Nat.mod_lt _ hj⟩
  let H : Graph (Fin k) (Fin (k+r)) := ⟨G.l ∘ f,G.r ∘ f⟩
  refine ⟨H,fun e => hG (f e),?_⟩
  intro x hx
  have him : G.cut x ⊆ (H.cut x).image f := by
    intro i hi
    let e : Fin (k+r) := ⟨i.val,i.isLt.trans_le hjr⟩
    have he : f e = i := by apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
    refine mem_image.mpr ⟨e,Graph.mem_cut.mpr ?_,he⟩
    change x (G.l (f e)) ≠ x (G.r (f e))
    rw [he]
    exact Graph.mem_cut.mp hi
  exact (qG x hx).trans ((card_le_card him).trans card_image_le)

private abbrev Vert (α β : Type) (L : β → ℕ) := α ⊕ (Σ e : β, Fin (L e-1))
private abbrev Edge {β : Type} (L : β → ℕ) := Σ e : β, Fin (L e)

private def Graph.place {α β : Type} (G : Graph α β) (L : β → ℕ) (e : β) (i : ℕ) :
    Vert α β L :=
  if h₀ : i = 0 then .inl (G.l e)
  else if h₁ : i < L e then .inr ⟨e,⟨i-1,by omega⟩⟩ else .inl (G.r e)

private theorem Graph.place_zero {α β : Type} (G : Graph α β) (L : β → ℕ) (e : β) :
    G.place L e 0 = .inl (G.l e) := by simp [Graph.place]

private theorem Graph.place_end {α β : Type} (G : Graph α β) (L : β → ℕ) (e : β)
    {j : ℕ} (h₀ : 0 < j) (h₁ : L e ≤ j) :
    G.place L e j = .inl (G.r e) := by
  unfold Graph.place
  rw [dite_eq_right (by omega),dite_eq_right (by omega)]

private theorem Graph.place_mid {α β : Type} (G : Graph α β) (L : β → ℕ)
    (e : β) (j : ℕ) (h₀ : 0 < j) (h₁ : j < L e) :
    G.place L e j = .inr ⟨e,⟨j-1,by omega⟩⟩ := by
  unfold Graph.place
  rw [dite_eq_right (by omega),dite_eq_left h₁]

private def Graph.expand {α β : Type} (G : Graph α β) (L : β → ℕ) :
    Graph (Vert α β L) (Edge L) :=
  ⟨fun p => G.place L p.1 p.2.val, fun p => G.place L p.1 (p.2.val+1)⟩

private theorem Graph.expand_loopless {α β : Type} (G : Graph α β) (L : β → ℕ)
    (h : ∀ e, L e = 1 → G.l e ≠ G.r e) : (G.expand L).Loopless := by
  rintro ⟨e,i⟩
  change G.place L e i.val ≠ G.place L e (i.val+1)
  have hi := i.isLt
  by_cases h₀ : i.val = 0
  · rw [h₀,G.place_zero]
    by_cases h₁ : 1 < L e
    · rw [G.place_mid L e 1 (by decide) h₁]
      simp
    · rw [G.place_end L e (by decide : 0 < 1) (by omega)]
      exact fun he => h e (by omega) (Sum.inl.inj he)
  · rw [G.place_mid L e i.val (by omega) hi]
    by_cases h₁ : i.val+1 < L e
    · rw [G.place_mid L e (i.val+1) (by omega) h₁]
      intro he
      have hh := congrArg (fun z : Σ j : β, Fin (L j-1) => z.2.val) (Sum.inr.inj he)
      dsimp at hh
      omega
    · rw [G.place_end L e (by omega : 0 < i.val+1) (by omega)]
      simp

private theorem change_step {f : ℕ → Bool} {i j : ℕ} (h : i ≤ j) (h' : f i ≠ f j) :
    ∃ t, i ≤ t ∧ t < j ∧ f t ≠ f (t+1) := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    exact False.elim (h' (congrArg f he))
  | succ j ih =>
    have hj : i ≤ j := by
      by_contra hn
      have he : i = j+1 := by omega
      exact h' (by rw [he])
    by_cases he : f j = f (j+1)
    · obtain ⟨t,ht,ht',hd⟩ := ih hj (fun hf => h' (hf.trans he))
      exact ⟨t,ht,by omega,hd⟩
    · exact ⟨j,hj,by omega,he⟩

private theorem Graph.expand_lift {α β : Type} [Fintype β] (G : Graph α β) (L : β → ℕ)
    (hp : ∀ e, 0 < L e) (x : Vert α β L → Bool) :
    letI := Classical.decEq β
    G.cut (fun a => x (.inl a)) ⊆ ((G.expand L).cut x).image Sigma.fst := by
  classical
  intro e he
  have hd : x (G.place L e 0) ≠ x (G.place L e (L e)) := by
    rw [G.place_zero,G.place_end L e (hp e) le_rfl]
    exact Graph.mem_cut.mp he
  obtain ⟨t,_,ht,hd'⟩ := change_step (f := fun i => x (G.place L e i)) (Nat.zero_le _) hd
  exact mem_image.mpr ⟨⟨e,⟨t,ht⟩⟩,Graph.mem_cut.mpr hd',rfl⟩

private theorem Graph.two_steps {α β : Type} [Fintype β] (G : Graph α β) (L : β → ℕ)
    (hp : ∀ e, 0 < L e) {x : Vert α β L → Bool} {c : Bool}
    (hm : ∀ a, x (.inl a) = c) {e : β} {p : ℕ} (ht : p ≤ L e)
    (hd : x (G.place L e p) ≠ c) :
    ∃ i j : Fin (L e), i ≠ j ∧ (⟨e,i⟩ : Edge L) ∈ (G.expand L).cut x ∧
      (⟨e,j⟩ : Edge L) ∈ (G.expand L).cut x := by
  have hf : x (G.place L e 0) = c := by rw [G.place_zero,hm]
  have hl : x (G.place L e (L e)) = c := by rw [G.place_end L e (hp e) le_rfl,hm]
  obtain ⟨i,_,hi,hic⟩ := change_step (f := fun i => x (G.place L e i)) (Nat.zero_le p)
    (fun he => hd (he.symm.trans hf))
  obtain ⟨j,hj,hj',hjc⟩ := change_step (f := fun i => x (G.place L e i)) ht
    (fun he => hd (he.trans hl))
  exact ⟨⟨i,by omega⟩,⟨j,hj'⟩,fun H => by have := congrArg Fin.val H; simp at this; omega,
    Graph.mem_cut.mpr hic,Graph.mem_cut.mpr hjc⟩

private theorem Graph.expand_robust {α β : Type} [Fintype β] (G : Graph α β) (L : β → ℕ)
    (hp : ∀ e, 0 < L e) (hr : G.Robust 3) : (G.expand L).Robust 2 := by
  classical
  intro x hx
  let y (a : α) := x (.inl a)
  by_cases hy : Mono y
  · obtain ⟨c,hc⟩ := hy
    have hex : ∃ (e : β) (i : Fin (L e-1)), x (.inr ⟨e,i⟩) ≠ c := by
      by_contra H
      push Not at H
      apply hx
      refine ⟨c,?_⟩
      rintro (a | ⟨e,i⟩)
      · exact hc a
      · exact H e i
    obtain ⟨e,i,hi⟩ := hex
    have hlt : i.val+1 < L e := by have := i.isLt; omega
    obtain ⟨k,l,hne,hk,hl⟩ := G.two_steps L hp hc (e := e) hlt.le
      (by rw [G.place_mid L e (i.val+1) (by omega) hlt]; simpa using hi)
    have hh : (⟨e,k⟩ : Edge L) ≠ ⟨e,l⟩ := fun H => hne (Sigma.mk.inj_iff.mp H).2.eq
    have hsub : ({⟨e,k⟩,⟨e,l⟩} : Finset (Edge L)) ⊆ (G.expand L).cut x := by
      intro q hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    simpa [card_pair hh] using card_le_card hsub
  · have hcut := (hr y hy).trans ((card_le_card (G.expand_lift L hp x)).trans card_image_le)
    omega

private noncomputable def stripe {α β : Type} {L : β → ℕ} (e : β) (a b : ℕ) :
    Vert α β L → Bool
  | .inl _ => false
  | .inr ⟨f,k⟩ => @decide (f = e ∧ a ≤ k.val ∧ k.val < b) (Classical.propDecidable _)

private theorem Graph.stripe_place {α β : Type} (G : Graph α β) (L : β → ℕ)
    (e f : β) (a b p : ℕ) (hb : b < L e) :
    stripe (α := α) (L := L) e a b (G.place L f p) =
      @decide (f = e ∧ a < p ∧ p ≤ b) (Classical.propDecidable _) := by
  classical
  by_cases hp : p = 0
  · subst p
    simp [G.place_zero,stripe]
  by_cases hi : p < L f
  · rw [G.place_mid L f p (by omega) hi]
    by_cases hf : f = e
    · by_cases hg : a < p ∧ p ≤ b
      · have hh : a ≤ p-1 ∧ p-1 < b := by omega
        simp [stripe,hf,hg,hh]
      · have hh : ¬(a ≤ p-1 ∧ p-1 < b) := by omega
        simp [stripe,hf,hg,hh]
    · simp [stripe,hf]
  · rw [G.place_end L f (by omega : 0 < p) (by omega)]
    by_cases hf : f = e
    · subst f
      have hn : ¬ p ≤ b := by omega
      simp [stripe,hn]
    · simp [stripe,hf]

private theorem interval_jump (a b i : ℕ) (h : a < b) :
    (decide (a < i ∧ i ≤ b) ≠ decide (a < i+1 ∧ i+1 ≤ b)) ↔ i = a ∨ i = b := by
  classical
  by_cases h₀ : a < i ∧ i ≤ b <;> by_cases h₁ : a < i+1 ∧ i+1 ≤ b <;>
    simp [h₀,h₁] <;> omega

private theorem Graph.cut_stripe {α β : Type} [Fintype β] (G : Graph α β) (L : β → ℕ)
    (e : β) {i j : Fin (L e)} (h : i.val < j.val) :
    letI : DecidableEq (Edge L) := fun a b => Classical.propDecidable (a=b)
    (G.expand L).cut (stripe e i.val j.val) = {⟨e,i⟩,⟨e,j⟩} := by
  classical
  let : DecidableEq (Edge L) := fun a b => Classical.propDecidable (a=b)
  ext ⟨f,k⟩
  rw [Graph.mem_cut]
  change stripe e i.val j.val (G.place L f k.val) ≠
    stripe e i.val j.val (G.place L f (k.val+1)) ↔ (⟨f,k⟩ : Edge L) ∈ ({⟨e,i⟩,⟨e,j⟩} : Finset (Edge L))
  rw [G.stripe_place L e f _ _ _ j.isLt,G.stripe_place L e f _ _ _ j.isLt]
  by_cases hf : f = e
  · subst f
    simp only [true_and,mem_insert,mem_singleton,Sigma.mk.inj_iff,heq_iff_eq,Fin.ext_iff]
    exact interval_jump i.val j.val k.val h
  · have h₀ : (⟨f,k⟩ : Edge L) ≠ ⟨e,i⟩ := fun H => hf (congrArg Sigma.fst H)
    have h₁ : (⟨f,k⟩ : Edge L) ≠ ⟨e,j⟩ := fun H => hf (congrArg Sigma.fst H)
    simp [hf,h₀,h₁]

private theorem Graph.expand_classes {α β : Type} [Fintype β] (G : Graph α β) (L : β → ℕ)
    (hp : ∀ e, 0 < L e) (hr : G.Robust 3) (p q : Edge L) :
    (G.expand L).Together p q ↔ p.1 = q.1 := by
  classical
  let : DecidableEq (Edge L) := fun a b => Classical.propDecidable (a=b)
  constructor
  · rintro (rfl | ⟨x,hx⟩)
    · rfl
    · by_contra hn
      have hn' : p ≠ q := fun h => hn (congrArg Sigma.fst h)
      have hs : ((G.expand L).cut x).card = 2 := by rw [hx,card_pair hn']
      obtain ⟨c,hc⟩ : Mono (fun a => x (.inl a)) := by
        by_contra hm
        have hlong := (hr _ hm).trans ((card_le_card (G.expand_lift L hp x)).trans card_image_le)
        rw [hs] at hlong
        omega
      have hdiff : x (G.place L p.1 p.2.val) ≠ x (G.place L p.1 (p.2.val+1)) :=
        (Graph.mem_cut (G := G.expand L) (x := x) (e := p)).mp (by rw [hx]; exact mem_insert_self _ _)
      have hbad : ∃ j, j ≤ L p.1 ∧ x (G.place L p.1 j) ≠ c := by
        by_cases hh : x (G.place L p.1 p.2.val) = c
        · exact ⟨p.2.val+1,p.2.isLt,fun H => hdiff (hh.trans H.symm)⟩
        · exact ⟨p.2.val,p.2.isLt.le,hh⟩
      obtain ⟨j,hj,hj'⟩ := hbad
      obtain ⟨i,k,hik,hi,hk⟩ := G.two_steps L hp hc hj hj'
      rw [hx] at hi hk
      have same (t : Fin (L p.1)) (ht : (⟨p.1,t⟩ : Edge L) ∈ ({p,q} : Finset _)) :
          (⟨p.1,t⟩ : Edge L) = p := by
        apply (mem_insert.mp ht).resolve_right
        intro H
        have hh : (⟨p.1,t⟩ : Edge L) = q := mem_singleton.mp H
        have hf := congrArg (fun d : Edge L => d.1) hh
        exact hn hf
      exact hik (Sigma.mk.inj_iff.mp ((same i hi).trans (same k hk).symm)).2.eq
  · intro h
    obtain ⟨e,i⟩ := p
    obtain ⟨f,j⟩ := q
    change e = f at h
    subst f
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact Or.inr ⟨stripe e i.val j.val,G.cut_stripe L e hlt⟩
    · exact Or.inl (by rw [Fin.ext heq])
    · refine Or.inr ⟨stripe e j.val i.val,?_⟩
      rw [G.cut_stripe L e hgt,pair_comm]

private theorem path_fiber {β : Type} [Fintype β] (L : β → ℕ) (e : β) :
    (fiber (fun t : Edge L => t.1) e).card = L e := by
  let a : Fin (L e) ↪ Edge L :=
    ⟨fun i => ⟨e,i⟩,fun i j h => (Sigma.mk.inj_iff.mp h).2.eq⟩
  have h : fiber (fun t : Edge L => t.1) e = univ.map a := by
    ext ⟨f,i⟩
    rw [mem_fiber,mem_map]
    constructor
    · intro h
      change f=e at h
      subst f
      exact ⟨i,mem_univ _,rfl⟩
    · rintro ⟨j,_,hj⟩
      exact (congrArg Sigma.fst hj).symm
  rw [h,card_map,card_univ,Fintype.card_fin]

private theorem fiber_reindex {β β' κ : Type} [Fintype β] [Fintype β']
    (b : β ≃ β') (F : β → κ) (c : κ) :
    (fiber (F ∘ b.symm) c).card = (fiber F c).card := by
  have h : fiber (F ∘ b.symm) c = (fiber F c).map b.toEmbedding := by
    ext d
    rw [mem_fiber,mem_map]
    constructor
    · exact fun hd => ⟨b.symm d,mem_fiber.mpr hd,b.apply_symm_apply d⟩
    · rintro ⟨z,hz,rfl⟩
      simpa only [Function.comp_apply,Equiv.coe_toEmbedding,b.symm_apply_apply] using mem_fiber.mp hz
  rw [h,card_map]

private theorem Graph.realize {α β : Type} [Fintype α] [Fintype β] {a b : ℕ}
    (G : Graph α β) (L : β → ℕ) (hp : ∀ e, 0 < L e)
    (hlo : ∀ e, L e=1 → G.l e ≠ G.r e) (hr : G.Robust 3) (ha : 0 < a)
    (hvertices : Fintype.card α + (∑ e, (L e-1)) = a) (hedges : (∑ e, L e) = b) :
    ∃ E : Finset (Fin a × Fin b), Okay E ∧ (failSets E).card = ∑ e, cost (L e) := by
  have : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  let ea : Vert α β L ≃ Fin a := Fintype.equivOfCardEq (by simpa using hvertices)
  let eb : Edge L ≃ Fin b := Fintype.equivOfCardEq (by simpa using hedges)
  let H := (G.expand L).rename ea eb
  have hH : H.Loopless := Graph.rename_loopless (G.expand_loopless L hlo) ea eb
  have qH : H.Robust 2 := Graph.rename_robust (G.expand_robust L hp hr) ea eb
  let label : Fin b → β := (fun p : Edge L => p.1) ∘ eb.symm
  refine ⟨H.incs hH,H.incs_ok hH qH,?_⟩
  have hl (i j : Fin b) : H.Together i j ↔ label i = label j :=
    (Graph.rename_classes (G.expand L) ea eb i j).trans
      (G.expand_classes L hp hr (eb.symm i) (eb.symm j))
  rw [H.count_failures hH qH label hl]
  apply sum_congr rfl
  intro e _
  have hf : (fiber label e).card = L e :=
    (fiber_reindex eb (fun p : Edge L => p.1) e).trans (path_fiber L e)
  rw [hf]
  rfl

private def lengthAt {J : ℕ} (s v : ℕ) (i : Fin J) : ℕ :=
  if i.val < v then s+1 else s

private theorem length_sum (g : ℕ → ℕ) {J s v : ℕ} (h : v ≤ J) :
    (∑ i : Fin J, g (lengthAt s v i)) = (J-v)*g s + v*g (s+1) := by
  classical
  let D : Finset (Fin J) := univ.filter (fun i => i.val < v)
  let e : Fin v ≃ ↥D :=
    { toFun := fun i => ⟨⟨i.val,i.isLt.trans_le h⟩,mem_filter.mpr ⟨mem_univ _,i.isLt⟩⟩
      invFun := fun j => ⟨j.val.val,(mem_filter.mp j.property).2⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Subtype.ext (Fin.ext rfl) }
  have hc : D.card = v := by simpa using (Fintype.card_congr e).symm
  have hD : ((univ : Finset (Fin J)).filter (fun i => ¬ i.val < v)).card = J-v := by
    have H := card_filter_add_card_filter_not (s := (univ : Finset (Fin J))) (fun i => i.val < v)
    change D.card + _ = _ at H
    simp only [hc,card_univ,Fintype.card_fin] at H
    omega
  have ht (i : Fin J) : g (lengthAt s v i) = if i.val < v then g (s+1) else g s := by
    by_cases h : i.val < v <;> simp [lengthAt,h]
  simp_rw [ht]
  rw [sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hD]
  change D.card * g (s+1) + _ = _
  rw [hc,Nat.add_comm]
  rfl

private theorem upper_bound {a b : ℕ} (ha : 2 ≤ a) (hb : a ≤ b) :
    ∃ E : Finset (Fin a × Fin b), Okay E ∧ (failSets E).card = target a b := by
  classical
  by_cases he : a = b
  · subst b
    let G : Graph Unit Unit := ⟨fun _ => (),fun _ => ()⟩
    let L : Unit → ℕ := fun _ => a
    have hl : G.Robust 3 := by
      intro x hx
      exact False.elim (hx ⟨x (),by rintro ⟨⟩; rfl⟩)
    have hv : Fintype.card Unit + (∑ e : Unit, L e-1) = a := by simp [L]; omega
    have hB : (∑ e : Unit, L e) = a := by simp [L]
    obtain ⟨E,hE,hc⟩ := G.realize L (fun _ => by change 0 < a; omega)
      (fun e h => by change a=1 at h; omega) hl (by omega) hv hB
    exact ⟨E,hE,by simpa [target,L] using hc⟩
  · let r := b-a
    let k := min a (2*r)
    let J := k+r
    let s := b/J
    let v := b%J
    have hr : 0 < r := by omega
    have hk : 2 ≤ k := le_min ha (by omega)
    have hk' : k ≤ 2*r := min_le_right _ _
    have hka : k ≤ a := min_le_left _ _
    have hJ : 0 < J := by omega
    have hJb : J ≤ b := by omega
    have hv : v ≤ J := (Nat.mod_lt _ hJ).le
    have hs : 0 < s := Nat.div_pos hJb hJ
    let L : Fin J → ℕ := lengthAt s v
    have hLp (e : Fin J) : 0 < L e := by
      change 0 < lengthAt s v e
      unfold lengthAt
      split <;> omega
    have hB : (∑ e, L e) = b := by
      have hh := length_sum (fun t => t) (s := s) hv
      change (∑ e, L e) = (J-v)*s + v*(s+1) at hh
      rw [hh,Nat.mul_add,Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul,Nat.sub_add_cancel hv]
      exact Nat.div_add_mod b J
    have hvtx : Fintype.card (Fin k) + (∑ e, (L e-1)) = a := by
      have H : (∑ e : Fin J, (L e-1)) + J = b := by
        have hh : (∑ e : Fin J, ((L e-1)+1)) = ∑ e, L e :=
          sum_congr rfl (fun e _ => Nat.sub_add_cancel (hLp e))
        rw [sum_add_distrib,hB] at hh
        simpa using hh
      simp only [Fintype.card_fin]
      omega
    obtain ⟨G,hG,qG⟩ := core_exists k r hk hk'
    obtain ⟨E,hE,hc⟩ := G.realize L hLp (fun e _ => hG e) qG (by omega) hvtx hB
    refine ⟨E,hE,hc.trans ?_⟩
    have h := length_sum cost (s := s) hv
    change (∑ e, cost (L e)) = (J-v)*cost s + v*cost (s+1) at h
    simpa [target,he,k,r,J,s,v,Nat.add_comm] using h

private noncomputable def failFin {a b : ℕ} (E : Finset (Fin a × Fin b)) :
    Finset (Finset (Fin a × Fin b)) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  (E.powersetCard 2).filter (fun F => ∃ x y, ¬ Planted x y ∧
    ∀ e ∈ E \ F, x e.1 ≠ y e.2)

private theorem failFin_eq {a b : ℕ} (E : Finset (Fin a × Fin b)) :
    failFin E = failSets E := by
  let : ∀ p : Prop, Decidable p := Classical.propDecidable
  ext F
  simp only [failFin,mem_filter,mem_powersetCard,mem_failSets,Fails]
  constructor
  · rintro ⟨hF,x,y,hn,hw⟩
    refine ⟨hF,x,y,hn,?_⟩
    intro e he
    obtain ⟨he,hx⟩ := mem_wrong.mp he
    by_contra hh
    exact hw e (mem_sdiff.mpr ⟨he,hh⟩) hx
  · rintro ⟨hF,x,y,hn,hw⟩
    refine ⟨hF,x,y,hn,?_⟩
    intro e he hh
    exact (mem_sdiff.mp he).2 (hw (mem_wrong.mpr ⟨(mem_sdiff.mp he).1,hh⟩))


private abbrev EIdx (q : ℕ) := {p : Fin q × Fin q // p.1 < p.2}
private abbrev Shore {q : ℕ} (z : α → Fin q) (i : Fin q) := {u : α // z u = i}

private def NonPlanted {α : Type} {q : ℕ} (z w : α → Fin q) : Prop :=
  ¬ ∃ g : Equiv.Perm (Fin q), ∀ u, w u = g (z u)

private theorem extends_pair {α : Type} {q : ℕ} (z : α → Fin q) (p : EIdx q)
    (x : Shore z p.val.1 → Bool) (y : Shore z p.val.2 → Bool) (hn : ¬ Planted x y) :
    ∃ w : α → Fin q, NonPlanted z w ∧
      (∀ e : Shore z p.val.1 × Shore z p.val.2, w e.1.val = w e.2.val ↔ x e.1 = y e.2) ∧
      ∀ u v, z u < z v → w u = w v → (z u,z v) = p.val := by
  classical
  let i := p.val.1
  let j := p.val.2
  have hij : i<j := p.property
  let w (u : α) := if h : z u=i then (if x ⟨u,h⟩ then i else j)
    else if h : z u=j then (if y ⟨u,h⟩ then i else j) else z u
  have hx (u : Shore z i) : w u.val = if x u then i else j := by
    unfold w
    rw [dite_eq_left u.property]
  have hy (v : Shore z j) : w v.val = if y v then i else j := by
    unfold w
    rw [dite_eq_right (fun H => hij.ne (H.symm.trans v.property)),dite_eq_left v.property]
  have hcolors (b c : Bool) : (if b then i else j) = (if c then i else j) ↔ b=c := by
    cases b <;> cases c <;> simp [hij.ne,hij.ne.symm]
  have hf (u : α) : w u = z u ∨ w u = i ∨ w u = j := by
    unfold w
    split
    · cases x ⟨u,‹z u=i›⟩ <;> simp
    · split
      · cases y ⟨u,‹z u=j›⟩ <;> simp
      · exact Or.inl rfl
  have hout (u : α) (hi : z u ≠ i) (hj : z u ≠ j) : w u = z u := by
    simp [w,hi,hj]
  refine ⟨w,?_,fun ⟨u,v⟩ => by rw [hx,hy]; exact hcolors _ _,?_⟩
  · rintro ⟨g,hg⟩
    apply hn
    have hX (u u' : Shore z i) : x u=x u' := by
      apply (hcolors _ _).mp
      rw [← hx,← hx,hg,hg,u.property,u'.property]
    have hY (v v' : Shore z j) : y v=y v' := by
      apply (hcolors _ _).mp
      rw [← hy,← hy,hg,hg,v.property,v'.property]
    by_cases hU : Nonempty (Shore z i)
    · obtain ⟨u⟩ := hU
      refine ⟨x u,fun v => hX v u,fun v => ?_⟩
      have hne : x u ≠ y v := by
        intro h
        have he := (hcolors _ _).mpr h
        rw [← hx,← hy,hg,hg,u.property,v.property] at he
        exact hij.ne (g.injective he)
      exact (bool_vs_not _ _).mpr hne.symm
    · by_cases hV : Nonempty (Shore z j)
      · obtain ⟨v⟩ := hV
        exact ⟨!(y v),fun u => (hU ⟨u⟩).elim,fun v' => by simp [hY v' v]⟩
      · exact ⟨false,fun u => (hU ⟨u⟩).elim,fun v => (hV ⟨v⟩).elim⟩
  · intro u v hlt hEq
    have hp (u v : α) (hne : z u ≠ z v) (hEq : w u=w v) : z u=i ∨ z u=j := by
      by_contra H
      push Not at H
      rw [hout u H.1 H.2] at hEq
      exact (hf v).elim (fun he => hne (hEq.trans he))
        (fun h => h.elim (fun he => H.1 (hEq.trans he)) (fun he => H.2 (hEq.trans he)))
    rcases hp u v hlt.ne hEq with h₁ | h₁ <;>
      rcases hp v u hlt.ne.symm hEq.symm with h₂ | h₂
    · exact (hlt.ne (h₁.trans h₂.symm)).elim
    · exact Prod.ext h₁ h₂
    · exact (hij.not_gt (h₁ ▸ h₂ ▸ hlt)).elim
    · exact (hlt.ne (h₁.trans h₂.symm)).elim

private theorem Graph.cpt_cap {α β : Type} [Fintype α] [Fintype β]
    (G : Graph α β) (hG : G.Robust 2) (K : Finset β) [Fintype (Merge G K)] :
    Fintype.card (Merge G K) ≤ max 1 K.card := by
  classical
  let Q := Merge G K
  by_cases h : 1 < Fintype.card Q
  · have H (u : Q) : 2 ≤ (G.cut (fun v => mark u (G.cpt K v))).card := by
      apply hG
      obtain ⟨v,hv⟩ := G.cpt_surj K u
      obtain ⟨w,hw⟩ := Fintype.exists_ne_of_one_lt_card h u
      obtain ⟨t,ht⟩ := G.cpt_surj K w
      intro he
      have hh := mono_alt.mp he v t
      simp [mark,hv,ht,hw] at hh
    have h' : (∑ i : Q, (2:ℕ)) ≤ ∑ i : Q, (G.cut (fun v => mark i (G.cpt K v))).card :=
      sum_le_sum (fun i _ => H i)
    have h'' := h'.trans (G.sum_single_cuts K)
    simp only [sum_const,card_univ,nsmul_eq_mul] at h''
    change Fintype.card Q * 2 ≤ 2*K.card at h''
    exact (show Fintype.card Q ≤ K.card by omega).trans (le_max_right _ _)
  · exact (Nat.le_of_not_gt h).trans (le_max_left _ _)

private theorem Graph.cpt_const {α β γ : Type} {G : Graph α β} {K : Finset β}
    (x : α → γ) (h : ∀ e ∉ K, x (G.l e) = x (G.r e)) :
    ∀ u v, Relation.EqvGen (G.relation K) u v → x u = x v := by
  intro u v he
  induction he with
  | rel _ _ he =>
    obtain ⟨e,he,rfl,rfl⟩ := he
    exact h e he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

private theorem union_missing {α β C : Type} [Fintype α] [Fintype β] [Fintype C] [DecidableEq C]
    (G : Graph α β) (hr : G.Robust 2) (K : Finset β) (T : α → Finset C)
    (ht : ∀ v, 0 < (T v).card)
    (he : ∀ e ∉ K, ∃ c, c ∈ T (G.l e) ∧ c ∈ T (G.r e)) :
    (univ.biUnion T).card ≤ max 1 K.card + ∑ v, ((T v).card-1) := by
  classical
  let M := univ.biUnion T
  let H : Graph (α ⊕ ↥M) (Σ v : α, ↥(T v)) := ⟨fun i => .inl i.1,fun i =>
    .inr ⟨i.2.val,mem_biUnion.mpr ⟨i.1,mem_univ _,i.2.property⟩⟩⟩
  let F := Merge H (∅ : Finset (Σ v : α, ↥(T v)))
  let Q := Merge G K
  let : Fintype F := Fintype.ofFinite _
  let : Fintype Q := Fintype.ofFinite _
  let proj (v : α) : F := H.cpt ∅ (.inl v)
  have join (v : α) (c : C) (h : c ∈ T v) :
      proj v = H.cpt ∅ (.inr ⟨c,mem_biUnion.mpr ⟨v,mem_univ _,h⟩⟩) :=
    H.cpt_eq_of_nonrep (e := ⟨v,⟨c,h⟩⟩) (notMem_empty _)
  have hp (e : β) (h : e ∉ K) : proj (G.l e) = proj (G.r e) := by
    obtain ⟨c,h₁,h₂⟩ := he e h
    exact (join _ c h₁).trans (join _ c h₂).symm
  let f : Q → F := Quotient.lift proj (G.cpt_const proj hp)
  have surj : Function.Surjective f := by
    intro c
    obtain ⟨u,hu⟩ := H.cpt_surj ∅ c
    cases u with
    | inl v => exact ⟨G.cpt K v,hu⟩
    | inr t =>
      obtain ⟨v,_,hv⟩ := mem_biUnion.mp t.property
      exact ⟨G.cpt K v,(join _ t.val hv).trans hu⟩
  have hcap := (Fintype.card_le_of_surjective f surj).trans (G.cpt_cap hr K)
  have h := H.merge_bound (∅ : Finset (Σ v : α, ↥(T v)))
  simp only [Fintype.card_sum,Fintype.card_coe,Fintype.card_sigma,card_empty,Nat.sub_zero] at h
  have hs : (∑ v, (T v).card) = Fintype.card α + ∑ v, ((T v).card-1) := by
    calc
      _ = ∑ v, (1+((T v).card-1)) := sum_congr rfl (fun v _ => by have := ht v; omega)
      _ = _ := by simp [sum_add_distrib]
  rw [hs] at h
  change Fintype.card α + M.card ≤ Fintype.card F +
    (Fintype.card α + ∑ v, ((T v).card-1)) at h
  exact (show M.card ≤ Fintype.card F + ∑ v, ((T v).card-1) by omega).trans
    (Nat.add_le_add_right hcap _)

private def cyc {m : ℕ} (i : Fin m) : Fin m := ⟨(i.val+1)%m,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private theorem cyc_ne {m : ℕ} (hm : 2 ≤ m) (i : Fin m) : cyc i ≠ i := by
  intro h
  have he : (i.val+1)%m = i.val := congrArg Fin.val h
  by_cases hh : i.val+1 < m
  · rw [Nat.mod_eq_of_lt hh] at he
    omega
  · have hh : i.val+1=m := by have := i.isLt; omega
    rw [hh,Nat.mod_self] at he
    omega

private theorem cyc_inj {m : ℕ} : Function.Injective (@cyc m) := by
  intro i j h
  have eq : (i.val+1)%m = (j.val+1)%m := congrArg Fin.val h
  apply Fin.ext
  have hi := i.isLt; have hj := j.isLt
  by_cases h₁ : i.val+1 < m <;> by_cases h₂ : j.val+1 < m
  · rw [Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂] at eq; omega
  · rw [Nat.mod_eq_of_lt h₁,show j.val+1=m by omega,Nat.mod_self] at eq; omega
  · rw [Nat.mod_eq_of_lt h₂,show i.val+1=m by omega,Nat.mod_self] at eq; omega
  · omega

private theorem cyc_constant {m : ℕ} {α : Type} (f : Fin m → α) (h : ∀ i, f (cyc i)=f i)
    (hM : 0 < m) : ∀ i, f i = f ⟨0,hM⟩ := by
  rintro ⟨i,hi⟩
  induction i with
  | zero => rfl
  | succ k ih =>
    have hk : k < m := by omega
    have he : cyc ⟨k,hk⟩ = ⟨k+1,hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
    exact (congrArg f he).symm.trans ((h _).trans (ih hk))

private theorem stable_color {q m : ℕ} (hm : 0 < m) (w : Fin (q-1) → Fin m → Fin q)
    (c : Fin q) (occ : ∀ k, ∃ i, w i k=c)
    (h : ∀ k i j, w i k=c → w j (cyc k)=c → j ≤ i) :
    ∃ i : Fin (q-1), ∀ j k, w j k=c ↔ j=i := by
  classical
  choose f hf using occ
  have hEq (k : Fin m) : f (cyc k)=f k := by
    have hle (j : Fin m) : (f (cyc j)).val ≤ (f j).val := h j _ _ (hf j) (hf _)
    have he := Fintype.sum_equiv (Equiv.ofBijective cyc ⟨cyc_inj,Finite.surjective_of_injective cyc_inj⟩)
      (fun j : Fin m => (f (cyc j)).val) (fun j => (f j).val) (fun _ => rfl)
    by_contra hn
    have hlt : (f (cyc k)).val < (f k).val := lt_of_le_of_ne (hle k) (fun hg => hn (Fin.ext hg))
    exact (ne_of_lt (sum_lt_sum (f := fun j : Fin m => (f (cyc j)).val)
      (g := fun j => (f j).val) (fun j _ => hle j) ⟨k,mem_univ _,hlt⟩)) he
  have hf' := cyc_constant f hEq hm
  refine ⟨f ⟨0,hm⟩,fun j k => ⟨fun h₁ => ?_,fun h₂ => ?_⟩⟩
  · obtain ⟨l,hl⟩ := Finite.surjective_of_injective cyc_inj k
    have hJ : j ≤ f l := h l _ _ (hf _) (hl.symm ▸ h₁)
    have hK : f (cyc k) ≤ j := h k _ _ h₁ (hf _)
    rw [hf' l] at hJ
    rw [hf' (cyc k)] at hK
    exact le_antisymm hJ hK
  · exact (congrArg (fun j => w j k) (h₂.trans (hf' k).symm)).trans (hf k)

private abbrev Model (q m b : ℕ) := Fin b ⊕ (Fin (q-1) × Fin m)
private abbrev smallTag {q : ℕ} (i : Fin (q-1)) : Fin q := ⟨i.val+1,by have := i.isLt; omega⟩
private def tag {q m b : ℕ} (hq : 0 < q) : Model q m b → Fin q
  | .inl _ => ⟨0,hq⟩
  | .inr (i,_) => smallTag i
private theorem smallTag_inj {q : ℕ} : Function.Injective (@smallTag q) := by
  intro i j h
  apply Fin.ext
  have h' := congrArg Fin.val h
  change i.val+1=j.val+1 at h'
  omega

private def leftPair {c m : ℕ} (p : EIdx c × Fin m × Bool) : Fin c × Fin m :=
  (p.1.val.1,p.2.1)
private def rightPair {c m : ℕ} (p : EIdx c × Fin m × Bool) : Fin c × Fin m :=
  (p.1.val.2,if p.2.2 then cyc p.2.1 else p.2.1)

private def endp {α β : Type} (G : Graph α β) (e : β) (b : Bool) := if b then G.r e else G.l e

private abbrev Wires (q m b : ℕ) := (EIdx (q-1) × Fin m × Bool) ⊕ (Fin b × Fin (q-1) × Bool)

private def wire {q m b : ℕ} (G : Graph (Fin m) (Fin b)) :
    Wires q m b → Model q m b × Model q m b
  | .inl p => (.inr (leftPair p),.inr (rightPair p))
  | .inr (e,i,t) => (.inl e,.inr (i,endp G e t))

private theorem wire_inj {q m b : ℕ} (G : Graph (Fin m) (Fin b)) (hl : G.Loopless) (hm : 2 ≤ m) :
    Function.Injective (@wire q m b G) := by
  rintro (⟨p,k,d⟩|⟨e,i,t⟩) (⟨p',k',d'⟩|⟨e',i',t'⟩) h
  · obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    have L : (p.val.1,k) = (p'.val.1,k') := Sum.inr.inj h₁
    have R : (p.val.2,if d then cyc k else k) = (p'.val.2,if d' then cyc k' else k') := Sum.inr.inj h₂
    obtain ⟨ha,hk⟩ := Prod.mk.inj L
    obtain ⟨hb,hd⟩ := Prod.mk.inj R
    have hP : p=p' := Subtype.ext (Prod.ext ha hb)
    subst p'; subst k'
    obtain rfl : d=d' := by
      cases d <;> cases d'
      · rfl
      · exact (cyc_ne hm k hd.symm).elim
      · exact (cyc_ne hm k hd).elim
      · rfl
    rfl
  · have HH : (.inr (leftPair (p,k,d)) : Model q m b) = .inl e' := congrArg Prod.fst h
    cases HH
  · have HH : (.inl e : Model q m b) = .inr (leftPair (p',k',d')) := congrArg Prod.fst h
    cases HH
  · obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    have he : e=e' := Sum.inl.inj h₁
    have HE : (i,endp G e t) = (i',endp G e' t') := Sum.inr.inj h₂
    subst e'
    obtain ⟨hi,ht⟩ := Prod.mk.inj HE
    subst i'
    obtain rfl : t=t' := by
      cases t <;> cases t'
      · rfl
      · exact (hl e ht).elim
      · exact (hl e ht.symm).elim
      · rfl
    rfl

private theorem wire_order {q m b : ℕ} (hq : 0 < q) (G : Graph (Fin m) (Fin b)) (e : Wires q m b) :
    tag hq (wire G e).1 < tag hq (wire G e).2 := by
  rcases e with ⟨p,k,t⟩ | ⟨e,i,t⟩
  · change p.val.1.val+1 < p.val.2.val+1
    exact Nat.succ_lt_succ p.property
  · change 0 < i.val+1; omega

private def Clash {q m b : ℕ} (G : Graph (Fin m) (Fin b)) (w : Model q m b → Fin q) (e : Wires q m b) :=
  w (wire G e).1 = w (wire G e).2

private def smallColor {q m b : ℕ} (w : Model q m b → Fin q) (i : Fin (q-1)) (k : Fin m) :=
  w (.inr (i,k))

private noncomputable def missing {q m b : ℕ} (w : Model q m b → Fin q) (k : Fin m) : Finset (Fin q) := by
  classical
  exact univ \ univ.image (fun i : Fin (q-1) => smallColor w i k)

private theorem mem_missing {q m b : ℕ} {w : Model q m b → Fin q} {k : Fin m} {c : Fin q} :
    c ∈ missing w k ↔ ∀ i, smallColor w i k ≠ c := by
  classical
  simp [missing]

private def diagSet {q m b : ℕ} (w : Model q m b → Fin q) (k : Fin m) : Finset (EIdx (q-1)) :=
  univ.filter (fun p => smallColor w p.val.1 k = smallColor w p.val.2 k)

private theorem missing_pos {q m b : ℕ} (hq : 0 < q) (w : Model q m b → Fin q) (k : Fin m) :
    0 < (missing w k).card := by
  classical
  have h : (univ.image (fun i : Fin (q-1) => smallColor w i k)).card ≤ q-1 := by
    exact card_image_le.trans (by rw [card_univ,Fintype.card_fin])
  unfold missing
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

private theorem missing_le_diag {q m b : ℕ} (hq : 0 < q) (w : Model q m b → Fin q) (k : Fin m) :
    (missing w k).card-1 ≤ (diagSet w k).card := by
  classical
  let f (i : Fin (q-1)) := smallColor w i k
  let P := univ.image f
  let lead (c : ↥P) := ((mem_image.mp c.property).choose)
  have hf (c : ↥P) : f (lead c) = c.val := (mem_image.mp c.property).choose_spec.2
  have hi : Function.Injective lead := fun c d h => Subtype.ext ((hf c).symm.trans ((congrArg f h).trans (hf d)))
  let Q := univ.image lead
  let T : Finset (Fin (q-1)) := univ \ Q
  have hQ : Q.card=P.card := by
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe]
  let rep (i : Fin (q-1)) : Fin (q-1) := lead ⟨f i,mem_image_of_mem f (mem_univ i)⟩
  have rcol (i : Fin (q-1)) : f (rep i)=f i := hf _
  have rmem (i : Fin (q-1)) : rep i ∈ Q := mem_image_of_mem _ (mem_univ _)
  have hn (i : ↥T) : i.val ≠ rep i.val := fun h => (mem_sdiff.mp i.property).2 (h.symm ▸ rmem _)
  let d (i : ↥T) : ↥(diagSet w k) := if h : i.val < rep i.val then
    ⟨⟨(i.val,rep i.val),h⟩,mem_filter.mpr ⟨mem_univ _,(rcol i.val).symm⟩⟩
    else ⟨⟨(rep i.val,i.val),(lt_or_gt_of_ne (hn i)).resolve_left h⟩,mem_filter.mpr ⟨mem_univ _,rcol i.val⟩⟩
  let read (u : EIdx (q-1)) := if u.val.1 ∈ Q then u.val.2 else u.val.1
  have hread (i : ↥T) : read (d i).val=i.val := by
    unfold d
    split <;> simp [read,rmem,(mem_sdiff.mp i.property).2]
  have hI : Function.Injective d := fun i j he => Subtype.ext
    ((hread i).symm.trans ((congrArg (fun u : ↥(diagSet w k) => read u.val) he).trans (hread j)))
  have hC := Fintype.card_le_of_injective d hI
  simp only [Fintype.card_coe] at hC
  have hT : T.card = q-1-P.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hQ]
  have hmiss : (missing w k).card = q-P.card := by
    rw [missing,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

private def shifts {q m b : ℕ} (w : Model q m b → Fin q) : Finset (EIdx (q-1) × Fin m) :=
  univ.filter (fun p => smallColor w p.1.val.1 p.2 = smallColor w p.1.val.2 (cyc p.2))

private def bigBad {q m b : ℕ} (G : Graph (Fin m) (Fin b)) (w : Model q m b → Fin q) :
    Finset (Fin b × Fin (q-1) × Bool) :=
  univ.filter (fun p => w (.inl p.1) = smallColor w p.2.1 (endp G p.1 p.2.2))

private noncomputable def badWires {q m b : ℕ} (G : Graph (Fin m) (Fin b)) (w : Model q m b → Fin q) :
    Finset (Wires q m b) := by
  classical
  exact univ.filter (Clash G w)

private theorem total_clashes {q m b : ℕ} (G : Graph (Fin m) (Fin b)) (w : Model q m b → Fin q) :
    (badWires G w).card = (∑ k, (diagSet w k).card) + (shifts w).card + (bigBad G w).card := by
  classical
  unfold badWires
  rw [card_filter,Fintype.sum_sum_type]
  congr 1
  · let D (k : Fin m) (p : EIdx (q-1)) : ℕ :=
      if smallColor w p.val.1 k=smallColor w p.val.2 k then 1 else 0
    let S (p : EIdx (q-1)) (k : Fin m) : ℕ :=
      if smallColor w p.val.1 k=smallColor w p.val.2 (cyc k) then 1 else 0
    have H (p : EIdx (q-1)) (k : Fin m) :
      (∑ t : Bool, if Clash G w (Sum.inl (p,k,t)) then (1:ℕ) else 0) =
      D k p + S p k := by
      rw [Fintype.sum_bool]
      have e₀ : Clash G w (.inl (p,k,false)) ↔
          smallColor w p.val.1 k=smallColor w p.val.2 k := Iff.rfl
      have e₁ : Clash G w (.inl (p,k,true)) ↔
          smallColor w p.val.1 k=smallColor w p.val.2 (cyc k) := Iff.rfl
      by_cases h₀ : smallColor w p.val.1 k=smallColor w p.val.2 k <;>
        by_cases h₁ : smallColor w p.val.1 k=smallColor w p.val.2 (cyc k) <;>
        simp only [e₀,e₁,D,S,h₀,h₁,ite_true,ite_false] <;> first | rfl | exact Nat.add_comm _ _
    simp_rw [Fintype.sum_prod_type,H,sum_add_distrib]
    unfold diagSet shifts
    simp_rw [card_filter,Fintype.sum_prod_type]
    exact congrArg₂ Nat.add (sum_comm (f := fun p k => D k p)) rfl
  · unfold bigBad
    rw [card_filter]
    apply sum_congr rfl
    intro p _
    have H : Clash G w (.inr p) ↔ w (.inl p.1)=smallColor w p.2.1 (endp G p.1 p.2.2) := by
      rcases p with ⟨_,_,_⟩
      rfl
    by_cases he : w (.inl p.1)=smallColor w p.2.1 (endp G p.1 p.2.2) <;> simp [H,he]

private noncomputable def missAll {q m b : ℕ} (w : Model q m b → Fin q) := univ.biUnion (missing w)

private def loose {q m b : ℕ} (G : Graph (Fin m) (Fin b)) (w : Model q m b → Fin q) :=
  (bigBad G w).image (fun e => e.1)

private noncomputable def special {q m b : ℕ} (G : Graph (Fin m) (Fin b)) (w : Model q m b → Fin q) :=
  (loose G w).filter (fun e => w (.inl e) ∉ missAll w)

private theorem strong_loose {q m b : ℕ} (G : Graph (Fin m) (Fin b)) (w : Model q m b → Fin q)
    (e : Fin b) (h : w (.inl e) ∉ missAll w) :
    ∃ i j, (e,i,false) ∈ bigBad G w ∧ (e,j,true) ∈ bigBad G w := by
  classical
  have hh (t : Bool) : ∃ i, w (.inl e) = smallColor w i (endp G e t) := by
    by_contra H
    push Not at H
    exact h (mem_biUnion.mpr ⟨endp G e t,mem_univ _,mem_missing.mpr (fun i h => H i h.symm)⟩)
  obtain ⟨i,hi⟩ := hh false
  obtain ⟨j,hj⟩ := hh true
  exact ⟨i,j,mem_filter.mpr ⟨mem_univ _,hi⟩,mem_filter.mpr ⟨mem_univ _,hj⟩⟩

private theorem loose_enough {q m b : ℕ} (G : Graph (Fin m) (Fin b)) (w : Model q m b → Fin q) :
    (loose G w).card+(special G w).card ≤ (bigBad G w).card := by
  classical
  let K := loose G w
  let O := special G w
  let B := bigBad G w
  let D (e : Fin b) := B.filter (fun p => p.1=e)
  have e₁ (e : Fin b) (he : e ∈ K) : 1 ≤ (D e).card := by
    obtain ⟨p,hp,h⟩ := mem_image.mp he
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,h⟩⟩
  have e₂ (e : Fin b) (he : e ∈ O) : 2 ≤ (D e).card := by
    obtain ⟨i,j,hi,hj⟩ := strong_loose G w e (mem_filter.mp he).2
    have hne : (e,i,false) ≠ (e,j,true) := by simp
    have H : ({(e,i,false),(e,j,true)} : Finset _) ⊆ D e := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact mem_filter.mpr ⟨hi,rfl⟩
      · exact mem_filter.mpr ⟨hj,rfl⟩
    rw [← card_pair hne]
    exact card_le_card H
  have hsum : (∑ e : Fin b, (D e).card) = B.card :=
    (card_eq_sum_card_fiberwise (s := B) (t := univ) (f := Prod.fst) (fun p _ => mem_univ p.1)).symm
  have h (e : Fin b) : (if e ∈ K then 1 else 0) + (if e ∈ O then 1 else 0) ≤ (D e).card := by
    by_cases ho : e ∈ O
    · have hk : e ∈ K := (mem_filter.mp ho).1
      simpa only [hk,ho,ite_true] using e₂ e ho
    · by_cases hk : e ∈ K
      · simp only [hk,ho,ite_true,ite_false,add_zero]
        exact e₁ e hk
      · simp [hk,ho]
  have hh := sum_le_sum (s := (univ : Finset (Fin b))) (fun e _ => h e)
  rw [sum_add_distrib,hsum,← card_filter,← card_filter] at hh
  simpa only [filter_mem_eq_inter,univ_inter,K,O,B] using hh

private theorem missing_bound {q m b : ℕ} (hq : 0 < q) (G : Graph (Fin m) (Fin b))
    (hG : G.Robust 2) (w : Model q m b → Fin q) :
    (missAll w).card ≤ max 1 (loose G w).card + ∑ k, (diagSet w k).card := by
  classical
  apply (union_missing G hG (loose G w) (missing w) (missing_pos hq w) ?_).trans
    (Nat.add_le_add_left (sum_le_sum (fun k _ => missing_le_diag hq w k)) _)
  intro e he
  refine ⟨w (.inl e),mem_missing.mpr (fun i hi => he ?_),mem_missing.mpr (fun j hj => he ?_)⟩
  · exact mem_image.mpr ⟨(e,i,false),mem_filter.mpr ⟨mem_univ _,hi.symm⟩,rfl⟩
  · exact mem_image.mpr ⟨(e,j,true),mem_filter.mpr ⟨mem_univ _,hj.symm⟩,rfl⟩

private noncomputable def affected {q m b : ℕ} (G : Graph (Fin m) (Fin b)) (w : Model q m b → Fin q) :=
  ((missAll w) ∪ (shifts w).image (fun p => smallColor w p.1.val.1 p.2)) ∪
    (special G w).image (fun e => w (.inl e))

private theorem aff_size {q m b : ℕ} (hq : 0 < q) (G : Graph (Fin m) (Fin b)) (hG : G.Robust 2)
    (w : Model q m b → Fin q) :
    (affected G w).card ≤ if (bigBad G w).card=0 then (badWires G w).card+1 else (badWires G w).card := by
  classical
  let J := (shifts w).image (fun p => smallColor w p.1.val.1 p.2)
  let O := (special G w).image (fun e => w (.inl e))
  have hh : (affected G w).card ≤ (missAll w).card + (shifts w).card + (special G w).card :=
    (card_union_le ((missAll w) ∪ J) O).trans
      (Nat.add_le_add ((card_union_le _ J).trans (Nat.add_le_add_left card_image_le _)) card_image_le)
  have hb := missing_bound hq G hG w
  have hL := loose_enough G w
  have he := total_clashes G w
  by_cases h : (bigBad G w).card = 0
  · rw [ite_eq_left h]
    have H : (loose G w).card = 0 := by omega
    rw [H,max_eq_left (by decide : 0 ≤ 1)] at hb
    omega
  · rw [ite_eq_right h]
    have H : 1 ≤ (loose G w).card := by
      obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      exact card_pos.mpr ⟨p.1,mem_image_of_mem _ hp⟩
    rw [max_eq_right H] at hb
    omega

private theorem fixed {q m b : ℕ} (hq : 0 < q) (hm : 0 < m)
    (G : Graph (Fin m) (Fin b)) (w : Model q m b → Fin q) {c : Fin q} (hc : c ∉ affected G w) :
    ∃ i : Fin (q-1), ∀ v : Model q m b, w v=c ↔ tag hq v = smallTag i := by
  classical
  have hm' : c ∉ missAll w := fun h => hc (mem_union_left _ (mem_union_left _ h))
  have occ (k : Fin m) : ∃ i, smallColor w i k=c := by
    by_contra H
    push Not at H
    exact hm' (mem_biUnion.mpr ⟨k,mem_univ _,mem_missing.mpr H⟩)
  have ms (k : Fin m) (i j : Fin (q-1)) (hi : smallColor w i k=c)
      (hj : smallColor w j (cyc k)=c) : j ≤ i := by
    by_contra H
    let p : EIdx (q-1) := ⟨(i,j),lt_of_not_ge H⟩
    have hp : (p,k) ∈ shifts w := mem_filter.mpr ⟨mem_univ _,hi.trans hj.symm⟩
    exact hc (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(p,k),hp,hi⟩)))
  obtain ⟨i,hi⟩ := stable_color hm (smallColor w) c occ ms
  have noBig (e : Fin b) : w (.inl e) ≠ c := by
    intro eq
    have hn : w (.inl e) ∉ missAll w := eq.symm ▸ hm'
    obtain ⟨i,j,he,_⟩ := strong_loose G w e hn
    have hK : e ∈ special G w := mem_filter.mpr ⟨mem_image.mpr ⟨(e,i,false),he,rfl⟩,hn⟩
    exact hc (mem_union_right _ (mem_image.mpr ⟨e,hK,eq⟩))
  refine ⟨i,?_⟩
  rintro (e|⟨j,k⟩)
  · refine ⟨fun H => (noBig e H).elim,fun h => ?_⟩
    have H : 0=i.val+1 := congrArg Fin.val h
    omega
  · change smallColor w j k=c ↔ smallTag j=smallTag i
    exact (hi j k).trans ⟨congrArg smallTag,fun H => smallTag_inj H⟩

private theorem two_unsettled {q m b : ℕ} (hq : 0 < q) (hm : 0 < m) (hb : 0 < b)
    (G : Graph (Fin m) (Fin b)) (hG : G.Robust 2) (w : Model q m b → Fin q)
    (hw : NonPlanted (tag hq) w) :
    2 ≤ (badWires G w).card ∧ ((badWires G w).card ≤ 2 →
      ∃ p : EIdx q, (∀ e ∈ badWires G w, (tag hq (wire G e).1,tag hq (wire G e).2)=p.val) ∧
        (p.val.1.val = 0 →
          ∃ (c d : Fin q), c ≠ d ∧ ∀ v, (tag hq v = p.val.1 ∨ tag hq v = p.val.2) →
            w v = c ∨ w v = d)) := by
  classical
  let A := affected G w
  let C := (univ : Finset (Fin q)) \ A
  let f (c : ↥C) := (fixed hq hm G w (mem_sdiff.mp c.property).2).choose
  have hf (c : ↥C) (v : Model q m b) :
      w v=c.val ↔ tag hq v = smallTag (f c) :=
    (fixed hq hm G w (mem_sdiff.mp c.property).2).choose_spec v
  have hfI : Function.Injective f := by
    intro c d he
    let v : Model q m b := .inr (f c,⟨0,hm⟩)
    exact Subtype.ext (((hf c v).mpr rfl).symm.trans ((hf d v).mpr (congrArg smallTag he)))
  let T := (univ : Finset (Fin (q-1))) \ univ.image f
  have hA : T.card+1 = A.card := by
    have him : (univ.image f).card = C.card := by
      rw [card_image_of_injective _ hfI,card_univ,Fintype.card_coe]
    have hG : C.card ≤ q-1 := by
      rw [← him]
      simpa only [Fintype.card_fin] using card_le_univ (univ.image f)
    have hA : A.card ≤ q := by simpa only [Fintype.card_fin] using card_le_univ A
    have hC : C.card = q-A.card := by
      unfold C
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have HT : T.card=(q-1)-C.card := by
      unfold T
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,him]
    omega
  have hz (v : Model q m b) (i : Fin (q-1)) (h : tag hq v=smallTag i)
      (hn : w v ∈ A) : i ∈ T := by
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,?_⟩
    intro he
    obtain ⟨c,_,hc⟩ := mem_image.mp he
    exact (mem_sdiff.mp c.property).2 (((hf c v).mpr (h.trans (congrArg smallTag hc).symm)).symm ▸ hn)
  have hbA (e : Wires q m b) (he : Clash G w e) : w (wire G e).1 ∈ A := by
    by_contra hn
    let c : ↥C := ⟨w (wire G e).1,mem_sdiff.mpr ⟨mem_univ _,hn⟩⟩
    have h₁ := (hf c (wire G e).1).mp rfl
    have h₂ := (hf c (wire G e).2).mp he.symm
    exact (wire_order hq G e).ne (h₁.trans h₂.symm)
  let tags := T.image smallTag
  let U := insert (⟨0,hq⟩ : Fin q) tags
  have htags : tags.card = T.card := card_image_of_injective _ smallTag_inj
  have h0 : (⟨0,hq⟩ : Fin q) ∉ tags := by
    rintro hh
    obtain ⟨i,_,h⟩ := mem_image.mp hh
    have h' : i.val+1=0 := congrArg Fin.val h
    omega
  have hU : U.card=A.card := by
    unfold U
    rw [card_insert_of_notMem h0,htags,hA]
  have hv (v : Model q m b) (h : w v ∈ A) : tag hq v ∈ U := by
    cases v with
    | inl e => exact mem_insert_self _ _
    | inr v =>
      obtain ⟨i,k⟩ := v
      exact mem_insert_of_mem (mem_image.mpr ⟨i,hz _ i rfl h,rfl⟩)
  have hv' (v : Model q m b) (h : tag hq v ∈ U) : w v ∈ A := by
    by_contra hn
    let c : ↥C := ⟨w v,mem_sdiff.mpr ⟨mem_univ _,hn⟩⟩
    have hc := (hf c v).mp rfl
    rcases mem_insert.mp h with h | h
    · have h' : (f c).val+1=0 := congrArg Fin.val (hc.symm.trans h)
      omega
    · obtain ⟨i,hi,h⟩ := mem_image.mp h
      have he := smallTag_inj (h.trans hc)
      subst i
      exact (mem_sdiff.mp hi).2 (mem_image_of_mem _ (mem_univ c))
  have hdiff (e : Wires q m b) (he : Clash G w e) :
      {tag hq (wire G e).1,tag hq (wire G e).2} ⊆ U := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hv _ (hbA _ he)
    · exact hv _ (he ▸ hbA _ he)
  have hLe := aff_size hq G hG w
  change A.card ≤ (if (bigBad G w).card=0 then (badWires G w).card+1 else (badWires G w).card) at hLe
  have hsmall (h : (bigBad G w).card=0) (e : Wires q m b) (he : Clash G w e) :
      {tag hq (wire G e).1,tag hq (wire G e).2} ⊆ tags := by
    rcases e with ⟨p,k,t⟩ | ⟨e,i,t⟩
    · intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact mem_image.mpr ⟨_,hz _ _ rfl (hbA _ he),rfl⟩
      · exact mem_image.mpr ⟨_,hz _ _ rfl (he ▸ hbA _ he),rfl⟩
    · have hh : (e,i,t) ∈ bigBad G w := mem_filter.mpr ⟨mem_univ _,he⟩
      exact False.elim (by have := card_pos.mpr ⟨_,hh⟩; omega)
  have hn : (badWires G w).Nonempty := by
    by_contra H
    have hBad : (badWires G w).card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp H)
    have hB : (bigBad G w).card=0 := by have := total_clashes G w; omega
    rw [ite_eq_left hB,hBad,zero_add] at hLe
    have hT : T=∅ := card_eq_zero.mp (by omega)
    have hx : A.card=1 := by have := card_eq_zero.mpr hT; omega
    obtain ⟨a,ha⟩ := card_eq_one.mp hx
    let v (i : Fin q) : Model q m b := if h : i.val=0 then .inl ⟨0,hb⟩ else
      .inr (⟨i.val-1,by have := i.isLt; omega⟩,⟨0,hm⟩)
    have ht (i : Fin q) : tag hq (v i)=i := by
      unfold v
      split
      · apply Fin.ext; change 0=i.val; omega
      · apply Fin.ext; change (i.val-1)+1=i.val; omega
    have reps (u : Model q m b) : w u = w (v (tag hq u)) := by
      by_cases hn : w u ∈ A
      · have H₁ := hv _ hn
        have H₂ := hv' (v (tag hq u)) (by rwa [ht])
        rw [ha,mem_singleton] at hn H₂
        exact hn.trans H₂.symm
      · let c : ↥C := ⟨w u,mem_sdiff.mpr ⟨mem_univ _,hn⟩⟩
        exact ((hf c _).mpr ((ht _).trans ((hf c _).mp rfl))).symm
    have inj : Function.Injective (w ∘ v) := by
      intro i j eq
      change w (v i)=w (v j) at eq
      by_cases hn : w (v i) ∈ A
      · have H₁ := hv _ hn
        have H₂ := hv _ (eq ▸ hn)
        have hU' : U={⟨0,hq⟩} := by simp [U,tags,hT]
        rw [hU',mem_singleton,ht] at H₁ H₂
        exact H₁.trans H₂.symm
      · let c : ↥C := ⟨w (v i),mem_sdiff.mpr ⟨mem_univ _,hn⟩⟩
        exact (ht i).symm.trans (((hf c _).mp rfl).trans (((hf c _).mp eq.symm).symm.trans (ht j)))
    exact hw ⟨Equiv.ofBijective (w ∘ v) ⟨inj,Finite.surjective_of_injective inj⟩,reps⟩
  obtain ⟨e,he⟩ := hn
  have hc : Clash G w e := (mem_filter.mp he).2
  let p : EIdx q := ⟨(tag hq (wire G e).1,tag hq (wire G e).2),wire_order hq G e⟩
  let P : Finset (Fin q) := {p.val.1,p.val.2}
  have hP : P.card=2 := card_pair p.property.ne
  have hfloor : 2 ≤ (badWires G w).card := by
    by_cases hB : (bigBad G w).card=0
    · have H := card_le_card (hsmall hB e hc)
      change P.card ≤ tags.card at H
      rw [hP,htags] at H
      rw [ite_eq_left hB] at hLe
      omega
    · have H := card_le_card (hdiff e hc)
      change P.card ≤ U.card at H
      rw [hP,hU] at H
      rw [ite_eq_right hB] at hLe
      exact H.trans hLe
  refine ⟨hfloor,fun h => ⟨p,?_,?_⟩⟩
  · intro d hd
    have hh : Clash G w d := (mem_filter.mp hd).2
    have hsub : {tag hq (wire G d).1,tag hq (wire G d).2} ⊆ P := by
      by_cases hB : (bigBad G w).card=0
      · have HP := hsmall hB e hc
        change P ⊆ tags at HP
        rw [ite_eq_left hB] at hLe
        have hT : tags.card ≤ P.card := by omega
        exact (hsmall hB d hh).trans (eq_of_subset_of_card_le HP hT).symm.le
      · have HP := hdiff e hc
        change P ⊆ U at HP
        rw [ite_eq_right hB] at hLe
        have hT : U.card ≤ P.card := by omega
        exact (hdiff d hh).trans (eq_of_subset_of_card_le HP hT).symm.le
    have h₁ := hsub (mem_insert_self _ _)
    have h₂ := hsub (mem_insert_of_mem (mem_singleton_self _))
    have hlt := wire_order hq G d
    simp only [P,mem_insert,mem_singleton] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact False.elim (hlt.ne (h₁.trans h₂.symm))
    · exact Prod.ext h₁ h₂
    · exact False.elim (p.property.not_gt (h₁ ▸ h₂ ▸ hlt))
    · exact False.elim (hlt.ne (h₁.trans h₂.symm))
  · intro hzero
    have hB : (bigBad G w).card ≠ 0 := by
      intro hB
      have hh := hsmall hB e hc (mem_insert_self _ _)
      have hfirst : p.val.1 = ⟨0,hq⟩ := Fin.ext hzero
      change p.val.1 ∈ tags at hh
      rw [hfirst] at hh
      exact h0 hh
    rw [ite_eq_right hB] at hLe
    have hPa := card_le_card (hdiff e hc)
    change P.card ≤ U.card at hPa
    have H : A.card=2 := by omega
    obtain ⟨c,d,hn,hA'⟩ := card_eq_two.mp H
    refine ⟨c,d,hn,fun v hv => ?_⟩
    have htag : tag hq v ∈ P := mem_insert.mpr (hv.imp_right mem_singleton.mpr)
    have HH : w v ∈ A := hv' _ ((hdiff e hc) htag)
    rw [hA'] at HH
    simpa only [mem_insert,mem_singleton] using HH

private abbrev width (m b : ℕ) {q : ℕ} (i : Fin q) := if i.val=0 then b else m
private abbrev Charts {α : Type} {q : ℕ} (z : α → Fin q) (m b : ℕ) :=
  ∀ i, Fin (width m b i) ≃ Shore z i
private abbrev Bite {q : ℕ} (m b : ℕ) (p : EIdx q) := Fin m × Fin (width m b p.val.1)

private theorem right_width {q m b : ℕ} (p : EIdx q) : width m b p.val.2 = m := by
  unfold width
  apply ite_eq_right
  have h : p.val.1.val < p.val.2.val := p.property
  omega

private def rchart {α : Type} {q m b : ℕ} {z : α → Fin q}
    (c : Charts z m b) (p : EIdx q) : Fin m ≃ Shore z p.val.2 :=
  (finCongr (right_width p).symm).trans (c p.val.2)

private def link {α : Type} {q m b : ℕ} {z : α → Fin q}
    (c : Charts z m b) (p : EIdx q) : Bite m b p ↪ α × α :=
  ⟨fun a => ((c p.val.1 a.2).val,(rchart c p a.1).val),fun a d e =>
    Prod.ext ((rchart c p).injective (Subtype.ext (congrArg Prod.snd e)))
      ((c p.val.1).injective (Subtype.ext (congrArg Prod.fst e)))⟩

private theorem link_pair {α : Type} {q m b : ℕ} {z : α → Fin q}
    (c : Charts z m b) (p : EIdx q) (a : Bite m b p) :
    (z (link c p a).1,z (link c p a).2) = p.val :=
  Prod.ext (c p.val.1 a.2).property (rchart c p a.1).property

private theorem link_back {α : Type} {q m b : ℕ} {z : α → Fin q}
    (c : Charts z m b) (p : EIdx q) (a : α × α) (ha : (z a.1,z a.2)=p.val) :
    ∃ e, link c p e = a := by
  refine ⟨((rchart c p).symm ⟨a.2,congrArg Prod.snd ha⟩,
    (c p.val.1).symm ⟨a.1,congrArg Prod.fst ha⟩),?_⟩
  apply Prod.ext
  · exact congrArg Subtype.val ((c p.val.1).apply_symm_apply _)
  · exact congrArg Subtype.val ((rchart c p).apply_symm_apply _)

private noncomputable def sectionEdges {α : Type} {q m b : ℕ} {z : α → Fin q}
    (c : Charts z m b) (E : Finset (α × α)) (p : EIdx q) : Finset (Bite m b p) := by
  classical
  exact univ.filter (fun e => link c p e ∈ E)

private theorem section_mem {α : Type} {q m b : ℕ} {z : α → Fin q}
    {c : Charts z m b} {E : Finset (α × α)} {p : EIdx q} {e : Bite m b p} :
    e ∈ sectionEdges c E p ↔ link c p e ∈ E := by simp [sectionEdges]

private def Oriented {α : Type} {q : ℕ} (z : α → Fin q) (E : Finset (α × α)) : Prop :=
  ∀ e ∈ E, z e.1 < z e.2

private noncomputable def MonoEdges {α : Type} {q : ℕ} (E : Finset (α × α)) (w : α → Fin q) :
    Finset (α × α) := by classical exact E.filter (fun e => w e.1=w e.2)

private theorem mem_mono {α : Type} {q : ℕ} {E : Finset (α × α)} {w : α → Fin q} {a : α × α} :
    a ∈ MonoEdges E w ↔ a ∈ E ∧ w a.1=w a.2 := by simp [MonoEdges]

private def RobustE {α : Type} {q : ℕ} (z : α → Fin q) (E : Finset (α × α)) : Prop :=
  ∀ w, NonPlanted z w → 2 ≤ (MonoEdges E w).card

private noncomputable def FailedE {α : Type} {q : ℕ} (z : α → Fin q) (E : Finset (α × α)) :
    Finset (Finset (α × α)) := by
  classical
  exact (E.powersetCard 2).filter (fun F => ∃ w, NonPlanted z w ∧ MonoEdges E w ⊆ F)

private theorem mem_failed {α : Type} {q : ℕ} {z : α → Fin q} {E F : Finset (α × α)} :
    F ∈ FailedE z E ↔ (F ⊆ E ∧ F.card=2) ∧ ∃ w, NonPlanted z w ∧ MonoEdges E w ⊆ F := by
  simp [FailedE,mem_powersetCard]

private theorem planted_swap {A B : Type} {x : A → Bool} {y : B → Bool} :
    Planted y x ↔ Planted x y := by
  constructor <;> rintro ⟨c,hx,hy⟩ <;> exact ⟨!c,hy,fun _ => by simpa using hx _⟩

private theorem local_extends {α : Type} {q m b : ℕ} {z : α → Fin q}
    (c : Charts z m b) (E : Finset (α × α)) (ho : Oriented z E) (p : EIdx q)
    (x : Fin m → Bool) (y : Fin (width m b p.val.1) → Bool) (hn : ¬ Planted x y) :
    ∃ w : α → Fin q, NonPlanted z w ∧ MonoEdges E w = (wrong (sectionEdges c E p) x y).map (link c p) := by
  classical
  let yy : Shore z p.val.1 → Bool := y ∘ (c p.val.1).symm
  let xx : Shore z p.val.2 → Bool := x ∘ (rchart c p).symm
  have H : ¬ Planted yy xx := by
    rintro ⟨a,ha,hb⟩
    apply hn (planted_swap.mp ?_)
    exact ⟨a,fun i => by simpa [yy] using ha (c _ i),
      fun j => by simpa [xx] using hb (rchart c p j)⟩
  obtain ⟨w,hw,he,hjoin⟩ := extends_pair z p yy xx H
  refine ⟨w,hw,?_⟩
  ext v
  rw [mem_mono,mem_map]
  constructor
  · rintro ⟨hv,H⟩
    obtain ⟨e,rfl⟩ := link_back c p v (hjoin _ _ (ho _ hv) H)
    refine ⟨e,mem_wrong.mpr ⟨section_mem.mpr hv,?_⟩,rfl⟩
    have h := (he (c p.val.1 e.2,rchart c p e.1)).mp H
    simpa [xx,yy,eq_comm] using h
  · rintro ⟨e,he',rfl⟩
    obtain ⟨H,H'⟩ := mem_wrong.mp he'
    refine ⟨section_mem.mp H, (he (c p.val.1 e.2,rchart c p e.1)).mpr ?_⟩
    simpa [xx,yy,eq_comm] using H'

private theorem map_disjoint {α : Type} {q m b : ℕ} {z : α → Fin q}
    (c : Charts z m b) (E : Finset (α × α)) :
    ((univ : Finset (EIdx q)) : Set (EIdx q)).PairwiseDisjoint
      (fun p => (sectionEdges c E p).map (link c p)) := by
  intro p _ r _ hp
  apply disjoint_left.mpr
  intro v hv hs
  obtain ⟨a,_,rfl⟩ := mem_map.mp hv
  obtain ⟨t,_,Ht⟩ := mem_map.mp hs
  exact hp (Subtype.ext ((link_pair c p a).symm.trans ((congrArg (fun x : α × α => (z x.1,z x.2)) Ht.symm).trans (link_pair c r t))))

private theorem card_sections {α : Type} {q m b : ℕ} {z : α → Fin q}
    (c : Charts z m b) (E : Finset (α × α)) (ho : Oriented z E) :
    E.card = ∑ p : EIdx q, (sectionEdges c E p).card := by
  classical
  have eq : E = univ.biUnion (fun p : EIdx q => (sectionEdges c E p).map (link c p)) := by
    ext v
    constructor
    · intro hv
      let p : EIdx q := ⟨(z v.1,z v.2),ho _ hv⟩
      obtain ⟨e,he⟩ := link_back c p v rfl
      exact mem_biUnion.mpr ⟨p,mem_univ _,mem_map.mpr ⟨e,section_mem.mpr (he.symm ▸ hv),he⟩⟩
    · intro h
      obtain ⟨p,_,hh⟩ := mem_biUnion.mp h
      obtain ⟨e,he,rfl⟩ := mem_map.mp hh
      exact section_mem.mp he
  calc
    _ = (univ.biUnion (fun p : EIdx q => (sectionEdges c E p).map (link c p))).card :=
      congrArg Finset.card eq
    _ = _ := by rw [card_biUnion (map_disjoint c E)]; simp

private def mapFin {α β : Type} (e : α ↪ β) : Finset α ↪ Finset β :=
  ⟨Finset.map e,Finset.map_injective e⟩

private noncomputable def badSection {α : Type} {q m b : ℕ} {z : α → Fin q}
    (c : Charts z m b) (E : Finset (α × α)) (p : EIdx q) :=
  (failSets (sectionEdges c E p)).map (mapFin (link c p))

private theorem section_fail_in {α : Type} {q m b : ℕ} {z : α → Fin q}
    (c : Charts z m b) (E : Finset (α × α)) (ho : Oriented z E) (p : EIdx q) :
    badSection c E p ⊆ FailedE z E := by
  classical
  intro F hF
  obtain ⟨J,hJ,rfl⟩ := mem_map.mp hF
  obtain ⟨⟨hsub,hcard⟩,x,y,hxy,hbad⟩ := mem_failSets.mp hJ
  obtain ⟨w,hw,heq⟩ := local_extends c E ho p x y hxy
  refine mem_failed.mpr ⟨⟨?_,by change (J.map _).card=2; rw [card_map,hcard]⟩,w,hw,?_⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := mem_map.mp he
    exact section_mem.mp (hsub ha)
  · rw [heq]
    exact map_subset_map.mpr hbad

private theorem bS_disjoint {α : Type} {q m b : ℕ} {z : α → Fin q}
    (c : Charts z m b) (E : Finset (α × α)) :
    ((univ : Finset (EIdx q)) : Set (EIdx q)).PairwiseDisjoint (badSection c E) := by
  classical
  intro p hp s hs hps
  apply disjoint_left.mpr
  intro F hF hF'
  obtain ⟨P,hP,rfl⟩ := mem_map.mp hF
  obtain ⟨S,hS,hEq⟩ := mem_map.mp hF'
  obtain ⟨H,_⟩ := mem_failSets.mp hP
  obtain ⟨H',_⟩ := mem_failSets.mp hS
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < P.card by omega)
  let v := link c p u
  have hv : v ∈ (sectionEdges c E p).map (link c p) := mem_map.mpr ⟨u,H.1 hu,rfl⟩
  have hh : v ∈ S.map (link c s) := by rw [show S.map (link c s)=P.map (link c p) from hEq]; exact mem_map.mpr ⟨u,hu,rfl⟩
  obtain ⟨x,hx,hx'⟩ := mem_map.mp hh
  exact disjoint_left.mp (map_disjoint c E hp hs hps) hv (mem_map.mpr ⟨x,H'.1 hx,hx'⟩)

private theorem count_lower {α : Type} {q m b : ℕ} {z : α → Fin q}
    (c : Charts z m b) (E : Finset (α × α)) (ho : Oriented z E) :
    (∑ p : EIdx q, (failSets (sectionEdges c E p)).card) ≤ (FailedE z E).card := by
  classical
  have h : univ.biUnion (badSection c E) ⊆ FailedE z E := by
    intro a ha
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp ha
    exact section_fail_in c E ho p hp
  have h' := card_le_card h
  rw [card_biUnion (bS_disjoint c E)] at h'
  simpa only [badSection,card_map] using h'

private theorem local_robust {α : Type} {q m b : ℕ} {z : α → Fin q}
    (c : Charts z m b) (E : Finset (α × α)) (ho : Oriented z E) (hr : RobustE z E) :
    ∀ p x y, ¬ Planted x y → 2 ≤ (wrong (sectionEdges c E p) x y).card := by
  intro p x y hn
  obtain ⟨w,hw,he⟩ := local_extends c E ho p x y hn
  have h := hr _ hw
  rwa [he,card_map] at h

private theorem min_shore {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    (E : Finset (α × β)) (hR : ∀ x y, ¬ Planted x y → 2 ≤ (wrong E x y).card) :
    2*Fintype.card β ≤ E.card := by
  classical
  have hmin (t : β) : 2 ≤ (nbs E t).card := by
    let x : α → Bool := fun _ => false
    let y (v : β) := !mark t v
    have hn : ¬ Planted x y := by
      rintro ⟨c,hx,hy⟩
      have hc : false = c := hx (Classical.choice ‹Nonempty α›)
      have ht := hy t
      simp [y,mark, ← hc] at ht
    have hh := hR x y hn
    have heq : wrong E x y = E.filter (fun p => p.2=t) := by
      ext p
      rw [mem_wrong,mem_filter]
      by_cases h : p.2=t <;> simp [h,x,y,mark]
    rwa [heq,nbs_fiber] at hh
  rw [card_eq_sum_card_fiberwise (s := E) (t := (univ : Finset β))
    (f := Prod.snd) (fun p _ => mem_univ p.2)]
  have hh := sum_le_sum (s := (univ : Finset β)) (fun i _ => (nbs_fiber E i).symm ▸ hmin i)
  simpa [Nat.mul_comm] using hh

private theorem num_pairs (q : ℕ) : Fintype.card (EIdx q) = q.choose 2 := by
  classical
  let Q := (univ : Finset (Fin q)).powersetCard 2
  let f (p : EIdx q) : Q := ⟨{p.val.1,p.val.2},by simp [Q,mem_powersetCard,p.property.ne]⟩
  have hf : Function.Injective f := by
    intro u v h
    have hu := u.property
    have hv := v.property
    have he : ({u.val.1,u.val.2} : Finset (Fin q)) = {v.val.1,v.val.2} :=
      congrArg (fun p : Q => p.val) h
    have h₁ : u.val.1 = v.val.1 ∨ u.val.1 = v.val.2 := by
      have hh : u.val.1 ∈ ({v.val.1,v.val.2} : Finset (Fin q)) := by rw [← he]; simp
      simpa using hh
    have h₂ : u.val.2 = v.val.1 ∨ u.val.2 = v.val.2 := by
      have hh : u.val.2 ∈ ({v.val.1,v.val.2} : Finset (Fin q)) := by rw [← he]; simp
      simpa using hh
    apply Subtype.ext
    apply Prod.ext <;> rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> grind
  have hg : Function.Surjective f := by
    intro s
    obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (mem_powersetCard.mp s.property).2
    rcases lt_or_gt_of_ne hab with h|h
    · exact ⟨⟨(a,b),h⟩,Subtype.ext he.symm⟩
    · exact ⟨⟨(b,a),h⟩,Subtype.ext (by change ({b,a} : Finset (Fin q)) = s.val; rw [he,pair_comm])⟩
  rw [Fintype.card_congr (Equiv.ofBijective f ⟨hf,hg⟩),Fintype.card_coe,card_powersetCard]
  simp

private theorem smallTag_lt {q : ℕ} (u v : Fin (q-1)) :
    smallTag u < smallTag v ↔ u<v := by
  change u.val+1 < v.val+1 ↔ u.val < v.val
  omega

private def lowerTag {q : ℕ} (v : Fin q) (h : v.val ≠ 0) : Fin (q-1) :=
  ⟨v.val-1,by have := v.isLt; omega⟩

private theorem lowerTag_right {q : ℕ} (v : Fin q) (h : v.val ≠ 0) : smallTag (lowerTag v h) = v := by
  apply Fin.ext
  change (v.val-1)+1=v.val
  omega

private theorem smallTag_ne {q : ℕ} (v : Fin (q-1)) : (smallTag v).val ≠ 0 := by
  change v.val+1 ≠ 0
  omega

private theorem lowerTag_left {q : ℕ} (v : Fin (q-1)) : lowerTag (smallTag v) (smallTag_ne v) = v :=
  smallTag_inj (lowerTag_right _ _)

private abbrev pairSplit {q : ℕ} (hq : 0 < q) : Fin (q-1) ⊕ EIdx (q-1) ≃ EIdx q where
  toFun
    | .inl i => ⟨(⟨0,hq⟩,smallTag i),by change 0 < i.val+1; omega⟩
    | .inr p => ⟨(smallTag p.val.1,smallTag p.val.2),(smallTag_lt _ _).mpr p.property⟩
  invFun p :=
    have h2 : p.val.2.val ≠ 0 := by have := p.property; change p.val.1.val < p.val.2.val at this; omega
    if h : p.val.1.val=0 then .inl (lowerTag p.val.2 h2) else
      .inr ⟨(lowerTag p.val.1 h,lowerTag p.val.2 h2),by
        apply (smallTag_lt _ _).mp
        rw [lowerTag_right,lowerTag_right]
        exact p.property⟩
  left_inv := by
    rintro (u | p)
    · simp only [dite_eq_left rfl]
      exact congrArg Sum.inl (lowerTag_left u)
    · simp only [dite_eq_right (smallTag_ne _),lowerTag_left]
  right_inv := by
    intro p
    by_cases h : p.val.1.val=0
    · simp only [dite_eq_left h]
      apply Subtype.ext
      exact Prod.ext (Fin.ext h.symm) (lowerTag_right _ _)
    · simp only [dite_eq_right h]
      apply Subtype.ext
      exact Prod.ext (lowerTag_right _ _) (lowerTag_right _ _)

private theorem weighted_pairs {q : ℕ} (hq : 0 < q) (a b : ℕ) :
    (∑ p : EIdx q, if p.val.1.val=0 then b else a) = (q-1).choose 2 * a + (q-1)*b := by
  rw [← Fintype.sum_equiv (pairSplit hq) _ (fun p => if p.val.1.val=0 then b else a) (fun _ => rfl)]
  rw [Fintype.sum_sum_type]
  simp [pairSplit,smallTag,num_pairs,Nat.add_comm]

private def Price (q m b : ℕ) := (q-1).choose 2*(2*m) + (q-1)*(2*b)
private noncomputable def Answer (q m b : ℕ) := (q-1).choose 2*cost m + (q-1)*target m b

private theorem total_price {q m b : ℕ} (hq : 0 < q) :
    (∑ p : EIdx q, 2*width m b p.val.1) = Price q m b := by
  simp_rw [width,mul_ite]
  exact weighted_pairs hq _ _

private theorem total_answer {q m b : ℕ} (hq : 0 < q) :
    (∑ p : EIdx q, target m (width m b p.val.1)) = Answer q m b := by
  have h (p : EIdx q) :
      target m (width m b p.val.1) = if p.val.1.val=0 then target m b else cost m := by
    by_cases he : p.val.1.val=0 <;> simp [width,he,target]
  simp_rw [h]
  exact weighted_pairs hq _ _

private theorem lower_multi {α : Type} {q m b : ℕ} {z : α → Fin q}
    (hq : 0 < q) (hm : 2 ≤ m) (hb : m ≤ b) (c : Charts z m b)
    (E : Finset (α × α)) (ho : Oriented z E) (hR : RobustE z E) (hE : E.card = Price q m b) :
    Answer q m b ≤ (FailedE z E).card := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have hr := local_robust c E ho hR
  have hmin (p : EIdx q) : 2*width m b p.val.1 ≤ (sectionEdges c E p).card := by
    simpa only [Fintype.card_fin] using min_shore _ (hr p)
  have hEq : (∑ p : EIdx q, 2*width m b p.val.1) = ∑ p : EIdx q, (sectionEdges c E p).card := by
    rw [total_price hq, ← card_sections c E ho,hE]
  have hexact (p : EIdx q) : (sectionEdges c E p).card = 2*width m b p.val.1 :=
    ((Finset.sum_eq_sum_iff_of_le (fun p _ => hmin p)).mp hEq p (mem_univ p)).symm
  have each (p : EIdx q) : target m (width m b p.val.1) ≤ (failSets (sectionEdges c E p)).card := by
    apply lower_bound hm _ _ ⟨by rw [Fintype.card_fin]; exact hexact p,hr p⟩
    unfold width
    split <;> omega
  rw [← total_answer hq]
  exact (sum_le_sum (fun p _ => each p)).trans (count_lower c E ho)

private def cycleG (m : ℕ) : Graph (Fin m) (Fin m) := ⟨id,cyc⟩

private theorem cycleG_robust {m : ℕ} (hm : 2 ≤ m) : (cycleG m).Robust 2 := by
  classical
  intro x hx
  let A := univ.filter (fun i : Fin m => x i=false ∧ x (cyc i)=true)
  let B := univ.filter (fun i : Fin m => x i=true ∧ x (cyc i)=false)
  let f (i : Fin m) : ℤ := if x i then 1 else 0
  have hd (i : Fin m) : f (cyc i) - f i = (if i ∈ A then 1 else 0)-(if i ∈ B then 1 else 0) := by
    cases h₁ : x i <;> cases h₂ : x (cyc i) <;> simp [A,B,f,h₁,h₂]
  have h' := Fintype.sum_equiv (Equiv.ofBijective cyc ⟨cyc_inj,Finite.surjective_of_injective cyc_inj⟩)
    (fun i : Fin m => f (cyc i)) f (fun _ => rfl)
  have H : (∑ i : Fin m, (f (cyc i)-f i))=0 := by rw [sum_sub_distrib,h',sub_self]
  simp_rw [hd] at H
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter] at H
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_one] at H
  have hf (i : Fin m) : i ∈ (cycleG m).cut x ↔ i ∈ A ∪ B := by
    rw [Graph.mem_cut,mem_union]
    cases h₁ : x i <;> cases h₂ : x (cyc i) <;> simp [cycleG,A,B,h₁,h₂]
  have he : (cycleG m).cut x = A∪B := Finset.ext hf
  have hab : Disjoint A B := disjoint_left.mpr (by intro e ha hb; simp [A,B] at ha hb; simp_all)
  rw [he,card_union_of_disjoint hab]
  by_contra h
  have hA : A.card=0 := by omega
  have hB : B.card=0 := by omega
  have Hw (i : Fin m) : x (cyc i)=x i := by
    by_contra H
    have he' : i ∈ A∪B := (hf i).mp (Graph.mem_cut.mpr (fun h => H h.symm))
    simp [card_eq_zero.mp hA,card_eq_zero.mp hB] at he'
  exact hx ⟨x ⟨0,by omega⟩,cyc_constant x Hw (by omega)⟩

private theorem square_full {m : ℕ} (hm : 2 ≤ m) (E : Finset (Fin m × Fin m)) (he : Okay E) :
    failSets E = E.powersetCard 2 := by
  have hl := lower_bound hm le_rfl E he
  have hs : failSets E ⊆ E.powersetCard 2 := by
    intro F hF
    exact mem_powersetCard.mpr (mem_failSets.mp hF).1
  apply eq_of_subset_of_card_le hs
  rw [card_powersetCard,he.1,Fintype.card_fin]
  simpa [target,cost] using hl

private theorem cycleG_loopless {m : ℕ} (hm : 2 ≤ m) : (cycleG m).Loopless :=
  fun k => (cyc_ne hm k).symm

private noncomputable def modelEdges {q m b : ℕ} (G : Graph (Fin m) (Fin b)) (hl : G.Loopless) (hm : 2 ≤ m) :
    Finset (Model q m b × Model q m b) :=
  univ.map ⟨wire G,wire_inj G hl hm⟩

private theorem model_mem {q m b : ℕ} {G : Graph (Fin m) (Fin b)} {hl : G.Loopless} {hm : 2 ≤ m}
    {a : Model q m b × Model q m b} :
    a ∈ modelEdges G hl hm ↔ ∃ e, wire G e=a := by simp [modelEdges]

private theorem model_oriented {q m b : ℕ} (hq : 0 < q)
    (G : Graph (Fin m) (Fin b)) (hl : G.Loopless) (hm : 2 ≤ m) :
    Oriented (tag hq) (@modelEdges q m b G hl hm) := by
  intro e he
  obtain ⟨p,rfl⟩ := model_mem.mp he
  exact wire_order hq G p

private theorem model_bad {q m b : ℕ} (G : Graph (Fin m) (Fin b)) (hl : G.Loopless) (hm : 2 ≤ m)
    (w : Model q m b → Fin q) : MonoEdges (modelEdges G hl hm) w =
      (badWires G w).map ⟨wire G,wire_inj G hl hm⟩ := by
  classical
  ext e
  rw [mem_mono,model_mem,mem_map]
  constructor
  · rintro ⟨⟨p,rfl⟩,h⟩
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨p,rfl⟩,(mem_filter.mp hp).2⟩

private def bigger {q m b : ℕ} (hq : 0 < q) :
    Fin b ≃ Shore (@tag q m b hq) ⟨0,hq⟩ where
  toFun e := ⟨.inl e,rfl⟩
  invFun
    | ⟨.inl e,_⟩ => e
    | ⟨.inr (i,_),h⟩ => (smallTag_ne i (congrArg Fin.val h)).elim
  left_inv _ := rfl
  right_inv := by
    rintro ⟨e | ⟨i,j⟩,h⟩
    · rfl
    · exact (smallTag_ne i (congrArg Fin.val h)).elim

private def smaller {q m b : ℕ} (hq : 0 < q) (i : Fin (q-1)) :
    Fin m ≃ Shore (@tag q m b hq) (smallTag i) where
  toFun k := ⟨.inr (i,k),rfl⟩
  invFun
    | ⟨.inl _,h⟩ => (smallTag_ne i (congrArg Fin.val h.symm)).elim
    | ⟨.inr (_,k),_⟩ => k
  left_inv _ := rfl
  right_inv := by
    rintro ⟨e | ⟨j,k⟩,h⟩
    · exact (smallTag_ne i (congrArg Fin.val h.symm)).elim
    · have he : j=i := smallTag_inj h
      subst j
      rfl

private theorem width_big {q m b : ℕ} (hq : 0 < q) : width m b (⟨0,hq⟩ : Fin q)=b := by simp [width]
private theorem width_smaller {q m b : ℕ} (i : Fin (q-1)) : width m b (smallTag i)=m :=
  ite_eq_right (smallTag_ne i)

private def chartsModel {q m b : ℕ} (hq : 0 < q) : Charts (@tag q m b hq) m b :=
  fun i => if h : i.val=0 then
    (finCongr (ite_eq_left h)).trans ((bigger hq).trans
      (Equiv.subtypeEquivRight (fun _ => by rw [show i=⟨0,hq⟩ from Fin.ext h])))
  else
    (finCongr (ite_eq_right h)).trans ((smaller hq (lowerTag i h)).trans
      (Equiv.subtypeEquivRight (fun _ => by rw [lowerTag_right])))

private theorem chart_bigger {q m b : ℕ} (hq : 0 < q) (e : Fin (width m b (⟨0,hq⟩ : Fin q))) :
    ((chartsModel hq (⟨0,hq⟩ : Fin q) e).val : Model q m b) = .inl (e.cast (width_big hq)) := by
  rfl

private theorem chart_smaller {q m b : ℕ} (hq : 0 < q) (i : Fin (q-1))
    (e : Fin (width m b (smallTag i))) :
    ((chartsModel hq (smallTag i) e).val : Model q m b) = .inr (i,e.cast (width_smaller i)) := by
  unfold chartsModel
  split
  · rename_i h
    exact (smallTag_ne i h).elim
  change Sum.inr (lowerTag (smallTag i) _, _) = _
  apply congrArg Sum.inr
  exact Prod.ext (lowerTag_left i) (Fin.ext rfl)

private theorem model_rchart {q m b : ℕ} (hq : 0 < q) (p : EIdx q) (i : Fin (q-1))
    (hi : p.val.2=smallTag i) (k : Fin m) :
    ((rchart (chartsModel hq) p k).val : Model q m b) = .inr (i,k) := by
  have H (j : Fin q) (e : Fin (width m b j)) (he : j=smallTag i) :
      ((chartsModel hq j e).val : Model q m b) = .inr (i,⟨e.val,by
        exact e.isLt.trans_le ((congrArg (width m b) he).trans (width_smaller i)).le⟩) := by
    subst j
    rw [chart_smaller]
    rfl
  exact H p.val.2 ((finCongr (right_width p).symm) k) hi

private theorem local_model_big {q m b : ℕ} (hq : 0 < q) (G : Graph (Fin m) (Fin b))
    (hl : G.Loopless) (hm : 2 ≤ m) (i : Fin (q-1)) :
    sectionEdges (chartsModel hq) (modelEdges G hl hm) (pairSplit hq (.inl i)) = G.incs hl := by
  classical
  ext ⟨k,e⟩
  rw [section_mem,model_mem]
  change (∃ x, wire G x=link (chartsModel hq) (pairSplit hq (.inl i)) (k,e)) ↔
    ((k,e) : Fin m × Fin b) ∈ G.incs hl
  have he : link (chartsModel hq) (pairSplit hq (.inl i)) (k,e) =
      ((.inl e : Model q m b),(.inr (i,k) : Model q m b)) := by
    apply Prod.ext
    · exact chart_bigger hq e
    · exact model_rchart hq _ i rfl k
  rw [he,Graph.mem_incs]
  constructor
  · rintro ⟨⟨p,l,t⟩ | ⟨j,u,t⟩,hh⟩
    · have H : (.inr (leftPair (p,l,t)) : Model q m b) = .inl e := congrArg Prod.fst hh
      cases H
    · have h₁ : j=e := Sum.inl.inj (congrArg Prod.fst hh)
      have h₂ : endp G j t=k := congrArg Prod.snd (Sum.inr.inj (congrArg Prod.snd hh))
      subst j
      exact ⟨(t,e),Prod.ext h₂ rfl⟩
  · rintro ⟨⟨t,j⟩,h⟩
    have hj : j=e := congrArg Prod.snd h
    subst j
    exact ⟨.inr (e,i,t),Prod.ext rfl (congrArg Sum.inr (Prod.ext rfl (congrArg Prod.fst h)))⟩

private theorem local_model_small {q m b : ℕ} (hq : 0 < q) (G : Graph (Fin m) (Fin b))
    (hl : G.Loopless) (hm : 2 ≤ m) (p : EIdx (q-1)) :
    sectionEdges (chartsModel hq) (modelEdges G hl hm) (pairSplit hq (.inr p)) =
      (cycleG m).incs (cycleG_loopless hm) := by
  classical
  ext ⟨k,e⟩
  rw [section_mem,model_mem]
  change (∃ x, wire G x=link (chartsModel hq) (pairSplit hq (.inr p)) (k,e)) ↔
    ((k,e) : Fin m × Fin m) ∈ (cycleG m).incs (cycleG_loopless hm)
  have he : link (chartsModel hq) (pairSplit hq (.inr p)) (k,e) =
      ((.inr (p.val.1,e) : Model q m b),(.inr (p.val.2,k) : Model q m b)) := by
    apply Prod.ext
    · exact chart_smaller hq p.val.1 e
    · exact model_rchart hq _ p.val.2 rfl k
  rw [he,Graph.mem_incs]
  constructor
  · rintro ⟨⟨l,u,t⟩ | ⟨j,v,t⟩,hh⟩
    · have h₁ : u=e := congrArg Prod.snd (Sum.inr.inj (congrArg Prod.fst hh))
      have h₂ : (if t then cyc u else u)=k := congrArg Prod.snd (Sum.inr.inj (congrArg Prod.snd hh))
      subst u
      exact ⟨(t,e),Prod.ext h₂ rfl⟩
    · have H : (.inl j : Model q m b) = .inr (p.val.1,e) := congrArg Prod.fst hh
      cases H
  · rintro ⟨⟨t,j⟩,h⟩
    have hj : j=e := congrArg Prod.snd h
    subst j
    exact ⟨.inl (p,e,t),Prod.ext rfl (congrArg Sum.inr (Prod.ext rfl (congrArg Prod.fst h)))⟩

private theorem bool_pair_extract {a b c d : Fin n}
    (h : c ≠ d) (ha : a=c ∨ a=d) (hb : b=c ∨ b=d) :
    (decide (a=c) = decide (b=c)) ↔ a=b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [h,h.symm]

private theorem model_failure {q m b : ℕ} (hq : 0 < q) (hb : 0 < b)
    (G : Graph (Fin m) (Fin b)) (hl : G.Loopless) (hm : 2 ≤ m) (hG : G.Robust 2) :
    (FailedE (tag hq) (@modelEdges q m b G hl hm)).card =
      ∑ p : EIdx q, (failSets (sectionEdges (chartsModel hq) (modelEdges G hl hm) p)).card := by
  classical
  let E : Finset (Model q m b × Model q m b) := modelEdges G hl hm
  let chart := chartsModel (m := m) (b := b) hq
  have ho := model_oriented (q := q) hq G hl hm
  have hEq : FailedE (tag hq) E = univ.biUnion (badSection chart E) := by
    ext F
    constructor
    · intro H
      obtain ⟨⟨hFE,hF⟩,w,hw,hwrong⟩ := mem_failed.mp H
      have hbe := model_bad G hl hm w
      have hW : (badWires G w).card ≤ 2 := by
        have he : (MonoEdges E w).card ≤ F.card := card_le_card hwrong
        rw [hF,hbe,card_map] at he
        exact he
      obtain ⟨hfloor,hh⟩ := two_unsettled hq (by omega) hb G hG w hw
      obtain ⟨p,hp,hcl⟩ := hh hW
      have F_eq : MonoEdges E w = F := by
        apply eq_of_subset_of_card_le hwrong
        rw [hF,hbe,card_map]
        exact hfloor
      have tags (f : Model q m b × Model q m b) (hf : f ∈ F) : (tag hq f.1,tag hq f.2)=p.val := by
        rw [← F_eq,hbe] at hf
        obtain ⟨e,he,rfl⟩ := mem_map.mp hf
        exact hp e he
      let J := (sectionEdges chart E p).filter (fun e => link chart p e ∈ F)
      have hJ : J.map (link chart p)=F := by
        ext f
        rw [mem_map]
        constructor
        · rintro ⟨e,he,rfl⟩
          exact (mem_filter.mp he).2
        · intro hf
          obtain ⟨e,rfl⟩ := link_back chart p f (tags f hf)
          exact ⟨e,mem_filter.mpr ⟨section_mem.mpr (hFE hf),hf⟩,rfl⟩
      have cardJ : J.card=2 := by rw [← card_map (f := link chart p),hJ,hF]
      refine mem_biUnion.mpr ⟨p,mem_univ _,mem_map.mpr ⟨J,?_,hJ⟩⟩
      by_cases hz : p.val.1.val=0
      · obtain ⟨c,d,hcd,hr⟩ := hcl hz
        let x (u : Fin m) := decide (w (rchart chart p u).val=c)
        let y (v : Fin (width m b p.val.1)) := decide (w (chart p.val.1 v).val=c)
        have rew (e : Bite m b p) :
            x e.1=y e.2 ↔ w (link chart p e).1=w (link chart p e).2 := by
          have R₁ := hr (link chart p e).1 (Or.inl (congrArg Prod.fst (link_pair chart p e)))
          have R₂ := hr (link chart p e).2 (Or.inr (congrArg Prod.snd (link_pair chart p e)))
          exact (bool_pair_extract hcd R₂ R₁).trans eq_comm
        have hsubset : wrong (sectionEdges chart E p) x y ⊆ J := by
          intro e he
          obtain ⟨h₁,h₂⟩ := mem_wrong.mp he
          exact mem_filter.mpr ⟨h₁,F_eq ▸ mem_mono.mpr ⟨section_mem.mp h₁,(rew e).mp h₂⟩⟩
        have hn : ¬ Planted x y := by
          rintro ⟨c,hx,hy⟩
          obtain ⟨f,hf⟩ := card_pos.mp (show 0 < F.card by omega)
          obtain ⟨e,he,rfl⟩ := mem_map.mp (hJ.symm ▸ hf)
          have H := (rew e).mpr (mem_mono.mp (F_eq.symm ▸ hf)).2
          rw [hx,hy] at H
          cases c <;> simp at H
        exact mem_failSets.mpr ⟨⟨filter_subset _ _,cardJ⟩,x,y,hn,hsubset⟩
      · obtain ⟨u,rfl⟩ := (pairSplit hq).surjective p
        cases u with
        | inl i => exact (hz rfl).elim
        | inr p =>
          have hloc := local_model_small hq G hl hm p
          let low := (cycleG m).incs (cycleG_loopless hm)
          have hloc' : sectionEdges chart E (pairSplit hq (.inr p)) = low := hloc
          have hlocal : J ⊆ low :=
            Eq.mp (congrArg (fun D : Finset (Fin m × Fin m) => J ⊆ D) hloc') (filter_subset _ _)
          have hh : (J : Finset (Fin m × Fin m)) ∈ failSets low := by
            rw [square_full hm low ((cycleG m).incs_ok (cycleG_loopless hm) (cycleG_robust hm))]
            exact mem_powersetCard.mpr ⟨hlocal,cardJ⟩
          exact Eq.mp (congrArg (fun D : Finset (Fin m × Fin m) => J ∈ failSets D) hloc'.symm) hh
    · intro h
      obtain ⟨p,_,hh⟩ := mem_biUnion.mp h
      exact section_fail_in chart E ho p hh
  calc
    _ = (univ.biUnion (badSection chart E)).card := congrArg Finset.card hEq
    _ = _ := by
      rw [card_biUnion (bS_disjoint chart E)]
      apply sum_congr rfl
      intro p _
      exact card_map _

private theorem upper_model {q m b : ℕ} (hq : 0 < q) (hm : 2 ≤ m) (hb : m ≤ b) :
    ∃ E : Finset (Model q m b × Model q m b), Oriented (tag hq) E ∧ RobustE (tag hq) E ∧
      E.card = Price q m b ∧ (FailedE (tag hq) E).card = Answer q m b := by
  classical
  obtain ⟨E,hE,hval⟩ := upper_bound hm hb
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  obtain ⟨G,hl,rfl⟩ := represent_incs hE
  have hG := G.robust_of_ok hE
  let H := @modelEdges q m b G hl hm
  let c := chartsModel (m := m) (b := b) hq
  have ho := model_oriented (q := q) hq G hl hm
  have rb : RobustE (tag hq) H := by
    intro w hw
    have he := (two_unsettled hq (by omega) (by omega) G hG w hw).1
    rwa [model_bad,card_map]
  have hSlices (p : EIdx q) : (sectionEdges c H p).card = 2*width m b p.val.1 ∧
      (failSets (sectionEdges c H p)).card = target m (width m b p.val.1) := by
    obtain ⟨x,rfl⟩ := (pairSplit hq).surjective p
    cases x with
    | inl i =>
      rw [local_model_big hq G hl hm i]
      change (G.incs hl).card = 2*b ∧ (failSets (G.incs hl)).card=target m b
      exact ⟨by simpa only [Fintype.card_fin] using hE.1,hval⟩
    | inr p =>
      rw [local_model_small hq G hl hm p]
      change ((cycleG m).incs (cycleG_loopless hm)).card = 2*m ∧
        (failSets ((cycleG m).incs (cycleG_loopless hm))).card = target m m
      have hsize := (cycleG m).incs_card (cycleG_loopless hm)
      have he := (cycleG m).incs_ok (cycleG_loopless hm) (cycleG_robust hm)
      rw [square_full hm _ he,card_powersetCard,hsize,Fintype.card_fin]
      simp [target,cost]
  refine ⟨H,ho,rb,?_,?_⟩
  · rw [card_sections c H ho, ← total_price hq]
    exact sum_congr rfl (fun p _ => (hSlices p).1)
  · rw [model_failure hq (by omega) G hl hm hG, ← total_answer hq]
    exact sum_congr rfl (fun p _ => (hSlices p).2)

private theorem charts_exists {α : Type} [Fintype α] {q m b : ℕ} (z : α → Fin q)
    (hs : ∀ i, (univ.filter (fun v => z v=i)).card = width m b i) :
    Nonempty (Charts z m b) := by
  classical
  have h (i : Fin q) : Fintype.card (Shore z i) = width m b i := by
    rw [← hs i]
    exact Fintype.card_of_subtype _ (fun _ => by simp)
  exact ⟨fun i => Fintype.equivOfCardEq (by rw [Fintype.card_fin,h i])⟩

private def model_equiv {α : Type} {q m b : ℕ} (hq : 0 < q) {z : α → Fin q}
    (c : Charts z m b) : Model q m b ≃ α :=
  (Equiv.sigmaFiberEquiv (tag hq)).symm.trans
    ((Equiv.sigmaCongrRight (fun i => ((chartsModel hq i).symm).trans (c i))).trans
      (Equiv.sigmaFiberEquiv z))

private theorem labels_eq {α : Type} {q m b : ℕ} (hq : 0 < q) {z : α → Fin q}
    (c : Charts z m b) (v : Model q m b) :
    z (model_equiv hq c v) = tag hq v :=
  (c (tag hq v) ((chartsModel hq (tag hq v)).symm ⟨v,rfl⟩)).property

private theorem transfer_robust {α β : Type} {q : ℕ} {z : α → Fin q} {z' : β → Fin q}
    (e : α ≃ β) (hz : ∀ u, z' (e u)=z u) (E : Finset (α×α)) (hR : RobustE z E) :
    RobustE z' (E.map (e.prodCongr e).toEmbedding) := by
  intro w hw
  have hn : NonPlanted z (w ∘ e) := by
    rintro ⟨p,hp⟩
    refine hw ⟨p,fun v => ?_⟩
    simpa only [Function.comp_apply,e.apply_symm_apply, ← hz] using hp (e.symm v)
  have heq : MonoEdges (E.map (e.prodCongr e).toEmbedding) w =
      (MonoEdges E (w ∘ e)).map (e.prodCongr e).toEmbedding := by
    ext uv
    rw [mem_mono]
    constructor
    · rintro ⟨h,h'⟩
      obtain ⟨a,ha,rfl⟩ := mem_map.mp h
      exact mem_map.mpr ⟨a,mem_mono.mpr ⟨ha,h'⟩,rfl⟩
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_map.mp h
      obtain ⟨a,hB⟩ := mem_mono.mp ha
      exact ⟨mem_map.mpr ⟨_,a,rfl⟩,hB⟩
  rw [heq,card_map]
  exact hR _ hn

private theorem transfer_fail {α β : Type} {q : ℕ} {z : α → Fin q} {z' : β → Fin q}
    (e : α ≃ β) (hz : ∀ u, z' (e u)=z u) (E : Finset (α×α)) :
    (FailedE z' (E.map (e.prodCongr e).toEmbedding)).card = (FailedE z E).card := by
  classical
  let emb := (e.prodCongr e).toEmbedding
  let inv := (e.symm.prodCongr e.symm).toEmbedding
  let G := E.map emb
  have he (F : Finset (α×α)) : (F.map emb).map inv=F := by
    rw [map_map]
    have h : emb.trans inv = Function.Embedding.refl _ := by
      apply Function.Embedding.ext
      rintro ⟨x,y⟩
      exact Prod.ext (e.symm_apply_apply x) (e.symm_apply_apply y)
    rw [h,map_refl]
  have hi (F : Finset (β×β)) : (F.map inv).map emb=F := by
    rw [map_map]
    have h : inv.trans emb = Function.Embedding.refl _ := by
      apply Function.Embedding.ext
      rintro ⟨x,y⟩
      exact Prod.ext (e.apply_symm_apply x) (e.apply_symm_apply y)
    rw [h,map_refl]
  have HH (w : β → Fin q) : MonoEdges G w = (MonoEdges E (w ∘ e)).map emb := by
    ext p
    rw [mem_mono]
    constructor
    · rintro ⟨he,hw⟩
      obtain ⟨p,hp,rfl⟩ := mem_map.mp he
      exact mem_map.mpr ⟨p,mem_mono.mpr ⟨hp,hw⟩,rfl⟩
    · rintro H
      obtain ⟨p,hp,rfl⟩ := mem_map.mp H
      exact ⟨mem_map.mpr ⟨p,(mem_mono.mp hp).1,rfl⟩,(mem_mono.mp hp).2⟩
  have hnp (w : β → Fin q) : NonPlanted z' w ↔ NonPlanted z (w ∘ e) := by
    apply not_congr
    constructor <;> rintro ⟨p,hp⟩
    · exact ⟨p,fun u => (hp (e u)).trans (congrArg p (hz u))⟩
    · exact ⟨p,fun v => by simpa only [Function.comp_apply,e.apply_symm_apply, ← hz] using hp (e.symm v)⟩
  have HM (F : Finset (α×α)) : F.map emb ∈ FailedE z' G ↔ F ∈ FailedE z E := by
    simp only [mem_failed,card_map]
    constructor
    · rintro ⟨⟨hs,hc⟩,w,hw,hw'⟩
      rw [HH] at hw'
      exact ⟨⟨map_subset_map.mp hs,hc⟩,w ∘ e,(hnp _).mp hw,map_subset_map.mp hw'⟩
    · rintro ⟨⟨hs,hc⟩,w,hw,hw'⟩
      have heq : (w ∘ e.symm) ∘ e = w := by funext u; simp
      refine ⟨⟨map_subset_map.mpr hs,hc⟩,w ∘ e.symm,(hnp _).mpr (heq.symm ▸ hw),?_⟩
      rw [HH,heq]
      exact map_subset_map.mpr hw'
  have heq : FailedE z' G = (FailedE z E).map (mapFin emb) := by
    ext p
    constructor
    · intro hp
      refine mem_map.mpr ⟨p.map inv,?_ ,hi p⟩
      exact (HM _).mp (by rwa [hi])
    · intro hp
      obtain ⟨f,hf,rfl⟩ := mem_map.mp hp
      exact (HM _).mpr hf
  rw [heq,card_map]

private theorem realize_multi {α : Type} {q m b : ℕ} {z : α → Fin q}
    (hq : 0 < q) (hm : 2 ≤ m) (hb : m ≤ b) (c : Charts z m b) :
    ∃ E : Finset (α×α), Oriented z E ∧ RobustE z E ∧ E.card = Price q m b ∧
      (FailedE z E).card = Answer q m b := by
  obtain ⟨E,he,hr,hn,hF⟩ := upper_model (q := q) (m := m) (b := b) hq hm hb
  let e := model_equiv hq c
  refine ⟨E.map (e.prodCongr e).toEmbedding,?_,transfer_robust e (labels_eq hq c) E hr,
    (card_map _).trans hn,(transfer_fail e (labels_eq hq c) E).trans hF⟩
  intro p hp
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hp
  change z (e a.1)<z (e a.2)
  rw [labels_eq hq c a.1,labels_eq hq c a.2]
  exact he _ ha

private noncomputable def From {α : Type} (E : Finset (α×α))
    (hn : ∀ v, (v,v) ∉ E) : SimpleGraph α where
  Adj u v := (u,v) ∈ E ∨ (v,u) ∈ E
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => h.elim (hn u) (hn u)⟩

private noncomputable def rawEdges {α : Type} [Fintype α] {q : ℕ}
    (z : α → Fin q) (G : SimpleGraph α) : Finset (α×α) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  univ.filter (fun uv => z uv.1 < z uv.2 ∧ G.Adj uv.1 uv.2)

private theorem raw_mem {α : Type} [Fintype α] {q : ℕ} (z : α → Fin q)
    (G : SimpleGraph α) (p : α×α) :
    p ∈ rawEdges z G ↔ z p.1 < z p.2 ∧ G.Adj p.1 p.2 := by simp [rawEdges]

private theorem raw_from {α : Type} [Fintype α] {q : ℕ} (z : α → Fin q)
    (E : Finset (α×α)) (ho : Oriented z E) (hn : ∀ v, (v,v) ∉ E) :
    rawEdges z (From E hn) = E := by
  ext e
  rw [raw_mem]
  constructor
  · rintro ⟨h,he|he⟩
    · exact he
    · exact (h.not_gt (ho _ he)).elim
  · exact fun h => ⟨ho e h,Or.inl h⟩

private theorem filter_mono {α : Type} {q : ℕ} (E : Finset (α×α)) (w : α → Fin q)
    (d : ∀ p : Prop, Decidable p) :
    (@Finset.filter _ (fun uv => w uv.1=w uv.2) (fun _ => d _) E) = MonoEdges E w := by
  ext u
  exact (mem_filter (p := fun uv : α×α => w uv.1=w uv.2)).trans mem_mono.symm

private theorem fail_filter {α : Type} {q : ℕ} (z : α → Fin q) (E : Finset (α×α))
    (d : ∀ p : Prop, Decidable p) :
    (letI : ∀ p : Prop, Decidable p := d
     (E.powersetCard 2).filter (fun F => ∃ w, NonPlanted z w ∧ ∀ uv ∈ E \ F, w uv.1 ≠ w uv.2)) =
      FailedE z E := by
  let : DecidableEq (α×α) := fun u v => d _
  classical
  ext F
  rw [mem_filter,mem_failed]
  simp only [mem_powersetCard]
  constructor
  · rintro ⟨h₁,w,hw,h⟩
    refine ⟨h₁,w,hw,?_⟩
    intro e he
    obtain ⟨he,hw⟩ := mem_mono.mp he
    by_contra hn
    exact h e (mem_sdiff.mpr ⟨he,hn⟩) hw
  · rintro ⟨h₁,w,hw,h⟩
    refine ⟨h₁,w,hw,?_⟩
    intro e he hw
    exact (mem_sdiff.mp he).2 (h (mem_mono.mpr ⟨(mem_sdiff.mp he).1,hw⟩))

end PEqualNP.Outside.L_lib_3367_aux

set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_3367 :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (q m r : Nat), 2 ≤ q → 2 ≤ m → 1 ≤ r →
  let C := Fin q
  let V := Fin (q*m+r)
  ∀ (z : V → C),
  (∀ i : C, (Finset.univ.filter (fun v : V => z v = i)).card =
    if i.val = 0 then m+r else m) →
  let J := r + min m (2*r)
  let s := (m+r)/J
  let v := (m+r)%J
  let two := (J-v)*Nat.choose (2*s) 2 + v*Nat.choose (2*s+2) 2
  let price := Nat.choose (q-1) 2 * (2*m) + (q-1)*(2*(m+r))
  let answer := Nat.choose (q-1) 2 * Nat.choose (2*m) 2 + (q-1)*two
  let E := fun (G : SimpleGraph V) =>
    (Finset.univ : Finset (V × V)).filter (fun uv =>
      z uv.1 < z uv.2 ∧ G.Adj uv.1 uv.2)
  let wrong := fun (w : V → C) => ¬ ∃ g : Equiv.Perm C, ∀ u, w u = g (z u)
  let ok := fun (G : SimpleGraph V) =>
    (E G).card = price ∧ (∀ u v : V, G.Adj u v → z u ≠ z v) ∧
    (∀ w, wrong w → 2 ≤ ((E G).filter (fun uv => w uv.1 = w uv.2)).card)
  let fails := fun (G : SimpleGraph V) (F : Finset (V × V)) =>
    ∃ w, wrong w ∧ ∀ e ∈ E G \ F, w e.1 ≠ w e.2
  let count := fun (G : SimpleGraph V) => (((E G).powersetCard 2).filter (fails G)).card
  (∀ G, ok G → answer ≤ count G) ∧ (∃ G, ok G ∧ count G = answer) := by
  intro q m r hq hm hr C V z hz J s v two price answer E wrong ok fails count
  have hQ : 0 < q := by omega
  have hb : m ≤ m+r := by omega
  have hf (i : C) : (Finset.univ.filter (fun v : V => z v=i)).card =
      L_lib_3367_aux.width m (m+r) i := by
    have H := hz i
    have hE : Finset.univ.filter (fun v : V => z v=i) =
        @Finset.filter _ (fun v : V => z v=i) (fun _ => Classical.propDecidable _) Finset.univ := by
      exact congrArg (fun d => @Finset.filter _ (fun v : V => z v=i) d Finset.univ) (Subsingleton.elim _ _)
    rw [hE]
    by_cases h : i.val=0 <;> simp only [L_lib_3367_aux.width,h,ite_true,ite_false] at H ⊢ <;> exact H
  obtain ⟨ch⟩ := L_lib_3367_aux.charts_exists z hf
  have eo (G : SimpleGraph V) : L_lib_3367_aux.Oriented z (E G) :=
    fun e he => (L_lib_3367_aux.raw_mem z G e).mp he |>.1
  have equivCount (G : SimpleGraph V) : count G = (L_lib_3367_aux.FailedE z (E G)).card :=
    congrArg Finset.card (L_lib_3367_aux.fail_filter z (E G) Classical.propDecidable)
  have hAns : answer = L_lib_3367_aux.Answer q m (m+r) := by
    have H : ¬ m = m+r := by omega
    have hr' : m+r-m=r := by omega
    have H' : L_lib_3367_aux.target m (m+r)=two := by
      unfold L_lib_3367_aux.target L_lib_3367_aux.cost
      dsimp only
      rw [ite_eq_right H,hr',Nat.mul_add,Nat.mul_one]
    rw [L_lib_3367_aux.Answer,H']
    rfl
  constructor
  · intro G h
    rw [hAns,equivCount]
    refine L_lib_3367_aux.lower_multi hQ hm hb ch (E G) (eo G) ?_ h.1
    intro w hw
    have he := h.2.2 w hw
    rwa [L_lib_3367_aux.filter_mono (E G) w Classical.propDecidable] at he
  · obtain ⟨F,hO,hR,hP,hF⟩ := L_lib_3367_aux.realize_multi hQ hm hb ch
    have hn (u : V) : (u,u) ∉ F := fun h => (lt_irrefl _) (hO _ h)
    let G := L_lib_3367_aux.From F hn
    have he : E G = F := L_lib_3367_aux.raw_from z F hO hn
    refine ⟨G,⟨he.symm ▸ hP,?_,?_⟩,?_⟩
    · intro u v h
      rcases h with h | h
      · exact (hO _ h).ne
      · exact (hO _ h).ne.symm
    · intro w hw
      rw [L_lib_3367_aux.filter_mono (E G) w Classical.propDecidable,he]
      exact hR w hw
    · rw [equivCount,he,hF,hAns]
