import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3355_aux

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

end PEqualNP.Outside.L_lib_3355_aux

theorem PEqualNP.Outside.L_lib_3355 :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (a b : Nat), 2 ≤ a → a ≤ b →
  let r := b - a
  let J := r + min a (2*r)
  let s := b / J
  let v := b % J
  let answer := if a = b then Nat.choose (2*a) 2
    else (J-v) * Nat.choose (2*s) 2 + v * Nat.choose (2*s+2) 2
  let planted := fun (x : Fin a → Bool) (y : Fin b → Bool) =>
    ∃ c : Bool, (∀ u, x u = c) ∧ (∀ u, y u = !c)
  let ok := fun (E : Finset (Fin a × Fin b)) =>
    E.card = 2*b ∧ ∀ x y, ¬ planted x y → 2 ≤ (E.filter (fun e => x e.1 = y e.2)).card
  let failures := fun (E : Finset (Fin a × Fin b)) =>
    ((E.powersetCard 2).filter (fun F => ∃ x y, ¬ planted x y ∧
      ∀ e ∈ E \ F, x e.1 ≠ y e.2)).card
  (∀ E, ok E → answer ≤ failures E) ∧ (∃ E, ok E ∧ failures E = answer) := by
  intro a b ha hb
  dsimp only
  constructor
  · intro E hE
    have hE' : L_lib_3355_aux.Okay E := by
      simpa only [L_lib_3355_aux.Okay,L_lib_3355_aux.Planted,L_lib_3355_aux.wrong,Fintype.card_fin] using hE
    have h := L_lib_3355_aux.lower_bound ha hb E hE'
    convert h using 1
    · simp only [L_lib_3355_aux.target,L_lib_3355_aux.cost,Nat.mul_add,Nat.mul_one]
    · exact congrArg Finset.card (L_lib_3355_aux.failFin_eq E)
  · obtain ⟨E,hE,h⟩ := L_lib_3355_aux.upper_bound ha hb
    refine ⟨E,?_,?_⟩
    · simpa only [L_lib_3355_aux.Okay,L_lib_3355_aux.Planted,L_lib_3355_aux.wrong,Fintype.card_fin] using hE
    · convert h using 1
      · exact congrArg Finset.card (L_lib_3355_aux.failFin_eq E)
      · simp only [L_lib_3355_aux.target,L_lib_3355_aux.cost,Nat.mul_add,Nat.mul_one]
