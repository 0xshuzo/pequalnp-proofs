import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2202_aux

open SimpleGraph

theorem spread {α : Type} {G : SimpleGraph α} {u v : α} (h : G.Reachable u v)
    (P : α → Prop) (step : ∀ x y, G.Adj x y → P x → P y) : P u → P v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact id
  | cons h _ ih => exact fun a => ih (step _ _ h a)

def Side {α : Type} {T : SimpleGraph α} (e : T.Dart) (x : α) : Prop :=
  (T.deleteEdges {e.edge}).Reachable e.fst x

theorem start {α : Type} {T : SimpleGraph α} (e : T.Dart) : Side e e.fst :=
  ⟨.nil⟩

theorem finish_not {α : Type} {T : SimpleGraph α} (hT : T.IsTree) (e : T.Dart) : ¬Side e e.snd := by
  exact isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp hT.isAcyclic e.edge_mem)

theorem hop {α : Type} {T : SimpleGraph α} (e : T.Dart) {u v : α} (h : T.Adj u v)
    (he : s(u,v) ≠ e.edge) : Side e u ↔ Side e v := by
  have hh : (T.deleteEdges {e.edge}).Adj u v := deleteEdges_adj.mpr ⟨h,by simpa using he⟩
  exact ⟨fun hu => hu.trans hh.reachable,fun hv => hv.trans hh.symm.reachable⟩

theorem complement {α : Type} {T : SimpleGraph α} (hT : T.IsTree) (e : T.Dart) (x : α) :
    Side e.symm x ↔ ¬ Side e x := by
  constructor
  · intro h₁ h₂
    have h₁' : (T.deleteEdges {e.edge}).Reachable e.snd x := by simpa [Side] using h₁
    exact finish_not hT e (h₂.trans h₁'.symm)
  · intro h
    have hOr : Side e x ∨ Side e.symm x := by
      apply spread (hT.connected e.fst x) (fun z => Side e z ∨ Side e.symm z) _ (Or.inl (start e))
      intro a b ha hab
      by_cases hb : s(a,b) = e.edge
      · rcases Sym2.eq_iff.mp hb with ⟨h1,h2⟩|⟨h1,h2⟩
        · exact Or.inr (h2.symm ▸ start e.symm)
        · exact Or.inl (h2.symm ▸ start e)
      · exact hab.imp (hop e ha hb).mp (hop e.symm ha (by simpa using hb)).mp
    exact hOr.resolve_left h

theorem other_cut {α : Type} {T : SimpleGraph α} (d e : T.Dart)
    (he : ¬ Side d e.fst ∨ ¬ Side d e.snd) {x : α} (hx : Side d x) :
    Side e x ↔ Side e d.fst := by
  suffices h : Side d x ∧ (Side e x ↔ Side e d.fst) from h.2
  apply spread hx (fun z => Side d z ∧ (Side e z ↔ Side e d.fst)) _ ⟨start d,Iff.rfl⟩
  intro a b hab ha
  have hb : Side d b := ha.1.trans hab.reachable
  obtain ⟨had,_⟩ := deleteEdges_adj.mp hab
  have hn : s(a,b) ≠ e.edge := by
    intro hc
    rcases Sym2.eq_iff.mp hc with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact he.elim (fun h => h (h₁ ▸ ha.1)) (fun h => h (h₂ ▸ hb))
    · exact he.elim (fun h => h (h₂ ▸ hb)) (fun h => h (h₁ ▸ ha.1))
  exact ⟨hb,(hop e had hn).symm.trans ha.2⟩

def dart {α : Type} {T : SimpleGraph α} {u v : α} (h : T.Adj u v) : T.Dart := ⟨(u,v),h⟩

theorem branch {α : Type} {T : SimpleGraph α} (hT : T.IsTree) {u v w : α}
    (h₁ : T.Adj u v) (h₂ : T.Adj w u) (hw : w ≠ v) {x : α} :
    Side (dart h₂) x → Side (dart h₁) x := by
  intro hx
  have he : s(u,w) ≠ (dart h₁).edge := by
    intro h
    have e := Sym2.eq_iff.mp h
    exact e.elim (fun h => hw h.2) (fun h => h₁.ne h.1)
  have hW := (hop (dart h₁) h₂.symm he).mp (start (dart h₁))
  exact (other_cut (dart h₂) (dart h₁) (Or.inl (finish_not hT (dart h₂))) hx).mpr hW

theorem cover {α : Type} {T : SimpleGraph α} {u z : α} (hT : T.IsTree) (hz : z ≠ u) :
    ∃ w, ∃ h : T.Adj w u, Side (dart h) z := by
  have hh : z=u ∨ ∃ w, ∃ h : T.Adj w u, Side (dart h) z := by
    apply spread (hT.connected u z) (fun x => x=u ∨ ∃ w, ∃ h : T.Adj w u, Side (dart h) x) _ (Or.inl rfl)
    intro x y ha h
    by_cases hy : y=u
    · exact Or.inl hy
    · right
      rcases h with rfl|⟨w,hW,hx⟩
      · exact ⟨y,ha.symm,start (dart ha.symm)⟩
      · have he : s(x,y) ≠ (dart hW).edge := by
          intro he
          rcases Sym2.eq_iff.mp he with ⟨_,h⟩|⟨h,_⟩
          · exact hy h
          · exact finish_not hT (dart hW) (h ▸ hx)
        exact ⟨w,hW,(hop (dart hW) ha he).mp hx⟩
  exact hh.resolve_left hz

noncomputable def sideSet {α : Type} [Fintype α] {T : SimpleGraph α} (e : T.Dart) : Finset α := by
  classical
  exact Finset.univ.filter (Side e)

theorem mem_sideSet {α : Type} [Fintype α] {T : SimpleGraph α} (e : T.Dart) (x : α) :
    x ∈ sideSet e ↔ Side e x := by
  classical
  simp [sideSet]

theorem branch_smaller {α : Type} [Fintype α] {T : SimpleGraph α} (hT : T.IsTree)
    {u v w : α} (h₁ : T.Adj u v) (h₂ : T.Adj w u) (hw : w ≠ v) :
    (sideSet (dart h₂)).card < (sideSet (dart h₁)).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => (mem_sideSet _ _).mpr
    (branch hT h₁ h₂ hw ((mem_sideSet _ _).mp hx)),?_⟩
  intro he
  have hm := (mem_sideSet (dart h₁) u).mpr (start (dart h₁))
  exact finish_not hT (dart h₂) ((mem_sideSet _ _).mp (he.symm ▸ hm))

theorem branch_disj {α : Type} {T : SimpleGraph α} (hT : T.IsTree) {u v w : α}
    (h₁ : T.Adj v u) (h₂ : T.Adj w u) (hw : w ≠ v) {x : α}
    (hv : Side (dart h₁) x) (hx : Side (dart h₂) x) : False :=
  ((complement hT (dart h₁) x).mp (branch hT h₁.symm h₂ hw hx)) hv

section FiniteTree

variable {n v : Nat} {T : SimpleGraph (Fin v)} [DecidableRel T.Adj]

def Leaves (leaf : Fin n ↪ Fin v) : Finset (Fin v) := Finset.univ.map leaf

theorem named_mem (leaf : Fin n ↪ Fin v) (u : Fin v) :
    u ∈ Leaves leaf ↔ ∃ i, leaf i=u := by simp [Leaves]

theorem two_neighbors (hDeg : T.degree u=3) (e : T.Adj u w) :
    ∃ p q, T.Adj p u ∧ T.Adj q u ∧ p ≠ w ∧ q ≠ w ∧ p ≠ q := by
  have h : w ∈ T.neighborFinset u := (T.mem_neighborFinset _ _).mpr e
  let P := (T.neighborFinset u).erase w
  have hP : P.card=2 := by simp [P,Finset.card_erase_of_mem h,SimpleGraph.card_neighborFinset_eq_degree,hDeg]
  have hex : P.Nontrivial := Finset.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨p,hp,q,hq,hn⟩ := hex
  have hp' := Finset.mem_erase.mp hp
  have hq' := Finset.mem_erase.mp hq
  exact ⟨p,q,((T.mem_neighborFinset _ _).mp hp'.2).symm,((T.mem_neighborFinset _ _).mp hq'.2).symm,hp'.1,hq'.1,hn⟩

theorem branch_leaf (hT : T.IsTree) (leaf : Fin n ↪ Fin v)
    (hDeg : ∀ u, (∀ i, leaf i ≠ u) → T.degree u=3) (e : T.Dart) :
    ∃ i, Side e (leaf i) := by
  classical
  induction e using WellFounded.induction (measure (fun e : T.Dart => (sideSet e).card)).wf with
  | h e ih =>
    by_cases hh : ∃ i, leaf i=e.fst
    · obtain ⟨i,hi⟩ := hh
      exact ⟨i,hi.symm ▸ start e⟩
    · have hd := hDeg e.fst (fun i h => hh ⟨i,h⟩)
      obtain ⟨a,_,ha,_,ha',_,_⟩ := two_neighbors hd e.adj
      obtain ⟨i,hi⟩ := ih (dart ha) (branch_smaller hT e.adj ha ha')
      exact ⟨i,branch hT e.adj ha ha' hi⟩

theorem singleton_side (hT : T.IsTree) {u w x : Fin v} (hdeg : T.degree u=1)
    (e : T.Adj u w) : Side (dart e) x ↔ x=u := by
  constructor
  · intro hh
    apply spread hh (fun z => z=u) _ rfl
    intro a b ha he
    subst a
    obtain ⟨hAdj,hNe⟩ := deleteEdges_adj.mp ha
    have hMem : b ∈ T.neighborFinset u := (T.mem_neighborFinset _ _).mpr hAdj
    have hMem' : w ∈ T.neighborFinset u := (T.mem_neighborFinset _ _).mpr e
    have hs : (T.neighborFinset u).card ≤ 1 := by simpa [hdeg]
    have hBW : b=w := Finset.card_le_one.mp hs _ hMem _ hMem'
    exact (hNe (by change s(u,b) ∈ {s(u,w)}; simp [hBW])).elim
  · rintro rfl
    exact start (dart e)

def ascending (T : SimpleGraph (Fin v)) [DecidableRel T.Adj] (s : Fin v → Bool) : Finset T.Dart :=
  Finset.univ.filter (fun d => d.fst < d.snd ∧ s d.fst ≠ s d.snd)

def cuts (T : SimpleGraph (Fin v)) [DecidableRel T.Adj] (s : Fin v → Bool) : Finset (Sym2 (Fin v)) :=
  (ascending T s).image SimpleGraph.Dart.edge

theorem cut_mem (s : Fin v → Bool) (e : T.Dart) : e.edge ∈ cuts T s ↔ s e.fst ≠ s e.snd := by
  constructor
  · intro he
    obtain ⟨d,hd,h⟩ := Finset.mem_image.mp he
    have ne := (Finset.mem_filter.mp hd).2.2
    rcases (dart_edge_eq_iff d e).mp h with rfl|rfl
    · exact ne
    · exact Ne.symm ne
  · intro h
    rcases lt_or_gt_of_ne e.fst_ne_snd with hl | hl
    · exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,h⟩,rfl⟩
    · exact Finset.mem_image.mpr ⟨e.symm,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,Ne.symm h⟩,e.edge_symm⟩

theorem cut_card (s : Fin v → Bool) : (cuts T s).card =
    ∑ u : Fin v, (Finset.univ.filter fun w : Fin v => u < w ∧ T.Adj u w ∧ s u ≠ s w).card := by
  classical
  have hinj : Set.InjOn (fun d : T.Dart => d.edge) (↑(ascending T s) : Set T.Dart) := by
    intro d hd e he h
    rcases (dart_edge_eq_iff d e).mp h with h|rfl
    · exact h
    · have hp := (Finset.mem_filter.mp hd).2.1
      have hq := (Finset.mem_filter.mp he).2.1
      exact (not_lt_of_ge hq.le hp).elim
  rw [cuts,Finset.card_image_of_injOn hinj]
  have hc := Finset.sum_card_fiberwise_eq_card_filter (ascending T s) (Finset.univ : Finset (Fin v))
    (fun d => d.fst)
  rw [show (ascending T s).filter (fun d => d.fst ∈ (Finset.univ : Finset (Fin v))) =
      ascending T s by simp] at hc
  rw [← hc]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.card_bij (fun d _ => d.snd)
  · intro d hd
    have hf := Finset.mem_filter.mp hd
    have h := (Finset.mem_filter.mp hf.1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf.2 ▸ h.1,hf.2 ▸ d.adj,hf.2 ▸ h.2⟩
  · intro d hd q hq he
    apply Dart.ext
    exact Prod.ext ((Finset.mem_filter.mp hd).2.trans (Finset.mem_filter.mp hq).2.symm) he
  · intro w hw
    obtain ⟨_,h₁,h₂,h₃⟩ := Finset.mem_filter.mp hw
    exact ⟨dart h₂,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁,h₃⟩,rfl⟩,rfl⟩

noncomputable def cutState (e : T.Dart) (x : Fin v) : Bool := by
  classical
  exact decide (Side e x)

theorem cutState_true (e : T.Dart) (x : Fin v) : cutState e x = true ↔ Side e x := by
  simp [cutState]

theorem cutState_start (e : T.Dart) : cutState e e.fst=true := (cutState_true _ _).mpr (start _)

theorem cutState_finish (hT : T.IsTree) (e : T.Dart) : cutState e e.snd=false := by
  exact Bool.eq_false_iff.mpr (fun h => finish_not hT e ((cutState_true _ _).mp h))

theorem cutState_symm (hT : T.IsTree) (e : T.Dart) (x : Fin v) :
    cutState e.symm x = !(cutState e x) := by
  apply Bool.eq_iff_iff.mpr
  simp [cutState_true,complement hT,Bool.eq_false_iff]

theorem cutState_cuts (hT : T.IsTree) (e : T.Dart) : cuts T (cutState e) = {e.edge} := by
  classical
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_singleton]
    by_contra h
    have he := hop e d.adj h
    have hB : cutState e d.fst = cutState e d.snd := by
      apply Bool.eq_iff_iff.mpr
      simpa only [cutState_true] using he
    exact (Finset.mem_filter.mp hd).2.2 hB
  · intro x hx
    rw [Finset.mem_singleton.mp hx,cut_mem,cutState_start,cutState_finish hT]
    decide

theorem state_agrees (s : Fin v → Bool) (e : T.Dart) {a b : Fin v}
    (hC : cuts T s = {e.edge}) (h : (T.deleteEdges {e.edge}).Reachable a b) : s b=s a := by
  apply spread h (fun x => s x=s a) _ rfl
  intro x y hxy hx
  rcases deleteEdges_adj.mp hxy with ⟨hA,hn⟩
  have he : s x=s y := by
    by_contra he
    have hm := (cut_mem s (dart hA)).mpr he
    rw [hC] at hm
    exact hn (Set.mem_singleton_iff.mpr (Finset.mem_singleton.mp hm))
  exact he.symm.trans hx

theorem one_cut (hT : T.IsTree) (s : Fin v → Bool) (hs : (cuts T s).card=1) :
    ∃ e : T.Dart, s=cutState e := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hs
  have hm : a∈cuts T s := by rw [ha]; simp
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hm
  have hn := (cut_mem s e).mp hm
  have key (d : T.Dart) (hh : s d.fst=true) (hl : s d.snd=false)
      (hd : cuts T s = {d.edge}) : s=cutState d := by
    funext x
    by_cases hx : Side d x
    · exact (state_agrees s d hd hx).trans (hh.trans ((cutState_true _ _).mpr hx).symm)
    · have he : Side d.symm x := (complement hT _ _).mpr hx
      have hD : cuts T s = {d.symm.edge} := by simpa using hd
      rw [state_agrees s d.symm hD he,show d.symm.fst=d.snd from rfl,hl]
      exact (Bool.eq_false_iff.mpr (fun h => hx ((cutState_true _ _).mp h))).symm
  cases h₁ : s e.fst <;> cases h₂ : s e.snd
  · exact (hn (h₁.trans h₂.symm)).elim
  · exact ⟨e.symm,key e.symm h₂ h₁ (by simpa using ha)⟩
  · exact ⟨e,key e h₁ h₂ ha⟩
  · exact (hn (h₁.trans h₂.symm)).elim

theorem nonconst_cuts (hT : T.IsTree) (s : Fin v → Bool) (h : ∃ x y, s x ≠ s y) :
    0 < (cuts T s).card := by
  obtain ⟨x,y,hxy⟩ := h
  by_contra! hh
  have he : cuts T s = ∅ := Finset.card_eq_zero.mp (by omega)
  have heq : s y=s x := by
    apply spread (hT.connected x y) (fun z => s z=s x) _ rfl
    intro a b hab ha
    have h : s a=s b := by
      by_contra hn
      have hg := (cut_mem s (dart hab)).mpr hn
      simp [he] at hg
    exact h.symm.trans ha
  exact hxy heq.symm

theorem fork_side (hT : T.IsTree) (e : T.Dart) (hdeg : T.degree e.fst=3) :
    ∃ a b : T.Dart, (sideSet a).card < (sideSet e).card ∧ (sideSet b).card < (sideSet e).card ∧
      ∀ x, x ≠ e.fst → cutState e x = (cutState a x || cutState b x) := by
  classical
  obtain ⟨p,q,hp,hq,hp',hq',hne⟩ := two_neighbors hdeg e.adj
  let P := (T.neighborFinset e.fst).erase e.snd
  have hP : P.card=2 := by
    rw [Finset.card_erase_of_mem ((T.mem_neighborFinset _ _).mpr e.adj)]
    simp [hdeg]
  have hpq : ({p,q} : Finset (Fin v)) = P := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rw [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact Finset.mem_erase.mpr ⟨hp',(T.mem_neighborFinset _ _).mpr hp.symm⟩
      · exact Finset.mem_erase.mpr ⟨hq',(T.mem_neighborFinset _ _).mpr hq.symm⟩
    · simp [hP,hne]
  refine ⟨dart hp,dart hq,branch_smaller hT e.adj hp hp',branch_smaller hT e.adj hq hq',fun x hx => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,cutState_true]
  constructor
  · intro hSide
    obtain ⟨w,hw,hwS⟩ := cover hT hx
    have hw' : w ≠ e.snd := by
      intro he
      subst w
      exact (complement hT e x).mp hwS hSide
    have hm : w ∈ P := Finset.mem_erase.mpr ⟨hw',(T.mem_neighborFinset _ _).mpr hw.symm⟩
    rw [← hpq,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact Or.inl hwS
    · exact Or.inr hwS
  · exact fun h => h.elim (branch hT e.adj hp hp') (branch hT e.adj hq hq')

theorem cutState_agree_away (e : T.Dart) {u w z a : Fin v} (hwu : T.Adj w u) (hw : Side (dart hwu) z)
    (ha : a=e.fst ∨ a=e.snd) (hu : a ≠ u) (hn : ¬Side (dart hwu) a) :
    cutState e z=cutState e u := by
  have he : s(w,u) ≠ e.edge := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rcases ha with he|he
      · exact hn ((he.trans h₁.symm).symm ▸ start (dart hwu))
      · exact hu (he.trans h₂.symm)
    · rcases ha with he|he
      · exact hu (he.trans h₂.symm)
      · exact hn ((he.trans h₁.symm).symm ▸ start (dart hwu))
  have hEnds : ¬ Side (dart hwu) e.fst ∨ ¬ Side (dart hwu) e.snd := by
    rcases ha with rfl|rfl
    · exact Or.inl hn
    · exact Or.inr hn
  apply Bool.eq_iff_iff.mpr
  simp only [cutState_true]
  exact (other_cut (dart hwu) e hEnds hw).trans (hop e hwu he)

noncomputable def LeafCode (leaf : Fin n ↪ Fin v) (e : T.Dart) : Fin n → Bool :=
  fun i => cutState e (leaf i)

theorem leafCode_injective (hT : T.IsTree) (leaf : Fin n ↪ Fin v)
    (hDeg : ∀ u, (∀ i, leaf i ≠ u) → T.degree u=3) :
    Function.Injective (LeafCode leaf : T.Dart → Fin n → Bool) := by
  classical
  intro e d he
  have key (u : Fin v) : cutState e u=cutState d u := by
    by_cases hN : ∃ i, leaf i=u
    · obtain ⟨i,rfl⟩ := hN
      exact congrFun he i
    have hu := hDeg u (fun i hi => hN ⟨i,hi⟩)
    let away (a : T.Dart) := if a.fst=u then a.snd else a.fst
    have away_mem (a : T.Dart) : away a=a.fst ∨ away a=a.snd := by
      unfold away
      split <;> simp
    have away_ne (a : T.Dart) : away a ≠ u := by
      unfold away
      split
      · rename_i h
        exact h ▸ a.snd_ne_fst
      · assumption
    let bad (x : Fin v) := (T.neighborFinset u).filter
      (fun w => ∃ h : T.Adj w u, Side (dart h) x)
    have hb (x : Fin v) : (bad x).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra hne
      obtain ⟨_,hI,hi'⟩ := Finset.mem_filter.mp hi
      obtain ⟨_,hJ,hj'⟩ := Finset.mem_filter.mp hj
      exact branch_disj hT hI hJ (Ne.symm hne) hi' hj'
    have hbad : (bad (away e) ∪ bad (away d)).card ≤ 2 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add (hb _) (hb _))
    have hN' : (T.neighborFinset u).card=3 := by simpa using hu
    have hDif : (T.neighborFinset u \ (bad (away e) ∪ bad (away d))).Nonempty := by
      by_contra h
      have hh : T.neighborFinset u ⊆ bad (away e) ∪ bad (away d) := by
        intro w hw
        by_contra hn
        exact h ⟨w,Finset.mem_sdiff.mpr ⟨hw,hn⟩⟩
      have := Finset.card_le_card hh
      omega
    obtain ⟨w,hw⟩ := hDif
    have hwu := ((T.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hw).1).symm
    have hNo (a : T.Dart) (hh : bad (away a) ⊆ bad (away e) ∪ bad (away d)) :
        ¬ Side (dart hwu) (away a) := fun hh' =>
      (Finset.mem_sdiff.mp hw).2 (hh (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1,hwu,hh'⟩))
    obtain ⟨i,hi⟩ := branch_leaf hT leaf hDeg (dart hwu)
    have h₁ := cutState_agree_away e hwu hi (away_mem e) (away_ne e) (hNo e Finset.subset_union_left)
    have h₂ := cutState_agree_away d hwu hi (away_mem d) (away_ne d) (hNo d Finset.subset_union_right)
    exact h₁.symm.trans ((congrFun he i).trans h₂)
  have hd : e.edge=d.edge := by
    have h := congrArg (cuts T) (funext key)
    simpa only [cutState_cuts hT,Finset.singleton_inj] using h
  rcases (dart_edge_eq_iff e d).mp hd with h|h
  · exact h
  · subst e
    have h' := key d.fst
    rw [cutState_start, cutState_symm hT, cutState_start] at h'
    contradiction

theorem peel (hT : T.IsTree) (s : Fin v → Bool) (hS : 0 < (cuts T s).card) (root : Fin v) :
    ∃ (d : T.Dart) (s' : Fin v → Bool), (cuts T s').card+1=(cuts T s).card ∧
      ∀ x, s x = if cutState d x then s d.fst else s' x := by
  classical
  let K := Finset.univ.filter (fun d : T.Dart => d.edge∈cuts T s ∧ ¬Side d root)
  have hK : K.Nonempty := by
    obtain ⟨e,he⟩ := Finset.card_pos.mp hS
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp he
    by_cases hr : Side d root
    · have hR : ¬ Side d.symm root := fun h => (complement hT _ _).mp h hr
      exact ⟨d.symm,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using he,hR⟩⟩
    · exact ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hr⟩⟩
  obtain ⟨d,hd,hmin⟩ := Finset.exists_min_image K (fun a => (sideSet a).card) hK
  have hd' := (Finset.mem_filter.mp hd).2
  have noCut (a : T.Dart) (h₁ : Side d a.fst) (h₂ : Side d a.snd) : s a.fst=s a.snd := by
    by_contra hn
    have hC := (cut_mem s a).mpr hn
    let g : T.Dart := if Side a root then a.symm else a
    have hG : g ∈ K := by
      by_cases h : Side a root
      · have h' : ¬ Side a.symm root := fun h' => (complement hT _ _).mp h' h
        simpa only [g,if_pos h] using (show a.symm∈K from Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,by simpa using hC,h'⟩)
      · simp only [g,if_neg h]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hC,h⟩
    have hEnds : Side d g.fst ∧ Side d g.snd := by
      unfold g
      split <;> first | exact ⟨h₁,h₂⟩ | exact ⟨h₂,h₁⟩
    have hEnd : ¬ Side d.symm g.fst := fun h => (complement hT _ _).mp h hEnds.1
    have notroot : ¬ Side g root := (Finset.mem_filter.mp hG).2.2
    have rootOther : Side d.symm root := (complement hT _ _).mpr hd'.2
    have hStable : ¬ Side g d.symm.fst := fun h =>
      notroot ((other_cut d.symm g (Or.inl hEnd) rootOther).mpr h)
    have hsub : sideSet g ⊆ sideSet d := by
      intro x hx
      apply (mem_sideSet _ _).mpr
      by_contra hh
      have hy : Side d.symm x := (complement hT _ _).mpr hh
      exact hStable ((other_cut d.symm g (Or.inl hEnd) hy).mp ((mem_sideSet _ _).mp hx))
    have hneq : sideSet g ≠ sideSet d := by
      intro he
      exact finish_not hT g ((mem_sideSet _ _).mp (he.symm ▸ (mem_sideSet _ _).mpr hEnds.2))
    have H := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hneq⟩)
    exact (not_lt_of_ge (hmin g hG)) H
  have uniform {x : Fin v} (hx : Side d x) : s x=s d.fst := by
    suffices H : Side d x ∧ s x=s d.fst from H.2
    apply spread hx (fun z => Side d z ∧ s z=s d.fst) _ ⟨start d,rfl⟩
    intro a b ha h
    have hb : Side d b := h.1.trans ha.reachable
    exact ⟨hb,(noCut (dart (deleteEdges_adj.mp ha).1) h.1 hb).symm.trans h.2⟩
  let s' (x : Fin v) := if Side d x then s d.snd else s x
  have hEq : cuts T s' = (cuts T s).erase d.edge := by
    ext q
    constructor
    · intro h
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
      have hC := (cut_mem s' a).mp h
      have hNe : a.edge ≠ d.edge := by
        intro h
        have he : s' d.fst=s' d.snd := by simp [s',start,finish_not hT d]
        rcases (dart_edge_eq_iff a d).mp h with rfl|rfl
        · exact hC he
        · exact hC he.symm
      have hs := hop d a.adj hNe
      by_cases ha : Side d a.fst
      · exact (hC (by simp [s',ha,hs.mp ha])).elim
      · have hb : ¬Side d a.snd := fun h => ha (hs.mpr h)
        exact Finset.mem_erase.mpr ⟨hNe,(cut_mem s a).mpr (by simpa [s',ha,hb] using hC)⟩
    · intro h
      obtain ⟨hNe,hC⟩ := Finset.mem_erase.mp h
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hC
      have hs := hop d a.adj hNe
      have hC' := (cut_mem s a).mp hC
      by_cases ha : Side d a.fst
      · exact (hC' (noCut a ha (hs.mp ha))).elim
      · have hb : ¬Side d a.snd := fun h => ha (hs.mpr h)
        exact (cut_mem s' a).mpr (by simpa [s',ha,hb] using hC')
  refine ⟨d,s',?_,fun x => ?_⟩
  · rw [hEq,Finset.card_erase_of_mem hd'.1]
    omega
  · by_cases h : Side d x
    · simp [(cutState_true d x).mpr h,uniform h]
    · have hh : cutState d x=false := Bool.eq_false_iff.mpr (fun hh => h ((cutState_true _ _).mp hh))
      simp [s',h,hh]

theorem named_neighbor (leaf : Fin n ↪ Fin v) (hL : ∀ i, T.degree (leaf i)=1) (i : Fin n) :
    ∃ a, T.Adj (leaf i) a := by
  have h : 0 < (T.neighborFinset (leaf i)).card := by simp [hL]
  obtain ⟨a,ha⟩ := Finset.card_pos.mp h
  exact ⟨a,(T.mem_neighborFinset _ _).mp ha⟩

theorem namedDart_count (leaf : Fin n ↪ Fin v) (hL : ∀ i, T.degree (leaf i)=1) :
    (Finset.univ.filter (fun d : T.Dart => d.fst ∈ Leaves leaf)).card=n := by
  classical
  choose a ha using named_neighbor leaf hL
  let D (i : Fin n) : T.Dart := dart (ha i)
  have hD : Function.Injective D := fun i j h => leaf.injective (congrArg (fun d : T.Dart => d.fst) h)
  have he : (Finset.univ.filter (fun d : T.Dart => d.fst ∈ Leaves leaf)) =
      (Finset.univ : Finset (Fin n)).image D := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,named_mem]
    constructor
    · rintro ⟨i,hi⟩
      refine ⟨i,Dart.ext _ _ (Prod.ext hi ?_)⟩
      have h₁ : a i ∈ T.neighborFinset (leaf i) := (T.mem_neighborFinset _ _).mpr (ha i)
      have h₂ : d.snd ∈ T.neighborFinset (leaf i) := (T.mem_neighborFinset _ _).mpr (hi.symm ▸ d.adj)
      exact Finset.card_le_one.mp (by simp [hL i]) _ h₁ _ h₂
    · rintro ⟨i,rfl⟩
      exact ⟨i,rfl⟩
  rw [he,Finset.card_image_of_injective _ hD,Finset.card_univ,Fintype.card_fin]

theorem allDart_count (hT : T.IsTree) (leaf : Fin n ↪ Fin v) (hL : ∀ i, T.degree (leaf i)=1)
    (hD : ∀ u, (∀ i, leaf i ≠ u) → T.degree u=3) :
    Fintype.card T.Dart = 4*n-6 := by
  classical
  let A := Leaves leaf
  have hA : A.card=n := by simp [A,Leaves]
  have hn : n≤v := Fintype.card_le_of_injective leaf leaf.injective |> fun h => by simpa using h
  have ha (x : Fin v) (hx : x∈A) : T.degree x=1 := by
    obtain ⟨i,rfl⟩ := (named_mem leaf x).mp hx
    exact hL i
  have hb (x : Fin v) (hx : x ∈ (Finset.univ \ A)) : T.degree x=3 := by
    apply hD x
    intro i he
    exact (Finset.mem_sdiff.mp hx).2 ((named_mem leaf x).mpr ⟨i,he⟩)
  have part : ∑ x : Fin v, T.degree x = n+3*(v-n) := by
    have e : ∑ x ∈ A, T.degree x = n := by
      rw [Finset.sum_congr rfl ha]
      simp [hA]
    have f : ∑ x ∈ (Finset.univ \ A), T.degree x = 3*(v-n) := by
      rw [Finset.sum_congr rfl hb,Finset.sum_const,Finset.card_sdiff_of_subset (Finset.subset_univ A)]
      simp [hA,Nat.mul_comm]
    rw [← Finset.sum_sdiff (Finset.subset_univ A) (f := fun x => T.degree x),e,f]
    omega
  have h := T.sum_degrees_eq_twice_card_edges
  have h2 := T.dart_card_eq_twice_card_edges
  have he := hT.card_edgeFinset
  rw [Fintype.card_fin] at he
  omega

theorem innerDart_count (hT : T.IsTree) (leaf : Fin n ↪ Fin v) (hN : 3≤n)
    (hL : ∀ i, T.degree (leaf i)=1) (hD : ∀ u, (∀ i, leaf i ≠ u) → T.degree u=3) :
    (Finset.univ.filter (fun d : T.Dart => d.fst ∉ Leaves leaf)).card=3*n-6 := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset T.Dart))
    (p := fun d => d.fst ∈ Leaves leaf)
  rw [namedDart_count leaf hL,Finset.card_univ,allDart_count hT leaf hL hD] at h
  omega

end FiniteTree

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev Word (n : Nat) := Fin n → Bool

def ins {n : Nat} (i : Fin n) : List Bool := List.ofFn (fun j : Fin n => decide (j=i))

def exec (G : List Gate) (w : List Bool) : List Bool := (Circuit.mk G 0).wires w

theorem exec_len (G : List Gate) (w : List Bool) : (exec G w).length=w.length+G.length := by
  induction G generalizing w with
  | nil => simp [exec,Circuit.wires]
  | cons a G ih =>
    change (exec G (w ++ [_])).length = _
    rw [ih]
    simp
    omega

theorem exec_preserve (G : List Gate) (w : List Bool) (i : Nat) (hi : i<w.length) :
    (exec G w).getD i false = w.getD i false := by
  induction G generalizing w with
  | nil => rfl
  | cons a G ih =>
    change (exec G (w++[_])).getD i false = _
    rw [ih _ (by simp; omega)]
    exact List.getD_append _ _ _ _ hi

theorem exec_append (G H : List Gate) (w : List Bool) :
    exec (G++H) w = exec H (exec G w) := by simp [exec,Circuit.wires,List.foldl_append]

theorem exec_new (G : List Gate) (w : List Bool) (g : Gate) :
    (exec (G++[g]) w).getD (w.length+G.length) false =
      g.op.eval (g.inputs.map fun i => (exec G w).getD i false) := by
  have h := exec_len G w
  rw [exec_append,← h]
  simp [exec,Circuit.wires]

def Good (n : Nat) (G : List Gate) : Prop := Monotone2 ⟨G,0⟩ ∧ ReadsBack n ⟨G,0⟩

theorem good_empty (n : Nat) : Good n [] := by
  simp [Good,Monotone2,ReadsBack]

theorem good_push {n : Nat} {G : List Gate} (hG : Good n G) (g : Gate)
    (hg : g.op=.and ∨ g.op=.or) (h : g.inputs.length≤2) (hv : ∀ i∈g.inputs, i<n+G.length) :
    Good n (G++[g]) := by
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact hG.1 a ha
    · obtain rfl := List.mem_singleton.mp ha
      exact ⟨by simpa using hg,h⟩
  · intro j hj i hi
    change i ∈ ((G++[g]).getD j ⟨.or,[]⟩).inputs at hi
    by_cases hz : j < G.length
    · rw [List.getD_append _ _ _ _ hz] at hi
      exact hG.2 j hz i hi
    · change j<(G++[g]).length at hj
      have he : j=G.length := by simp only [List.length_append,List.length_singleton] at hj; omega
      subst j
      simp at hi
      exact hv i hi

def Has {n : Nat} (G : List Gate) (f : Word n) : Prop :=
  ∃ i < n+G.length, ∀ x : Fin n, (exec G (ins x)).getD i false=f x

theorem has_input {n : Nat} (G : List Gate) (i : Fin n) :
    Has G (fun x => decide (i=x)) := by
  refine ⟨i.val,by have := i.isLt; omega,fun x => ?_⟩
  rw [exec_preserve G _ _ (by simp [ins,i.isLt]),ins,List.getD_eq_getElem _ _ (by simp [i.isLt])]
  simp

theorem keep {n : Nat} {G H : List Gate} {f : Word n} (hp : G <+: H) (hf : Has G f) : Has H f := by
  obtain ⟨R,rfl⟩ := hp
  obtain ⟨i,hI,hi⟩ := hf
  refine ⟨i,by simp only [List.length_append]; omega,fun x => ?_⟩
  rw [exec_append,exec_preserve R _ _ (by simpa only [exec_len,ins,List.length_ofFn] using hI),hi]

theorem has_congr {n : Nat} {G : List Gate} {f g : Word n} (h : Has G f) (e : ∀ i, f i=g i) : Has G g :=
  (funext e) ▸ h

structure Grow (n : Nat) (G H : List Gate) (s : Nat) : Prop where
  isInit : G <+: H
  legal : Good n H
  size : H.length ≤ G.length+s

theorem grow_self {n : Nat} {G : List Gate} (h : Good n G) : Grow n G G 0 :=
  ⟨List.prefix_rfl,h,by simp⟩

theorem grow_trans {n a b : Nat} {G H J : List Gate} (h : Grow n G H a)
    (h' : Grow n H J b) : Grow n G J (a+b) :=
  ⟨h.isInit.trans h'.isInit,h'.legal,by have := h.size; have := h'.size; omega⟩

def binary (b x y : Bool) : Bool := if b then x && y else x || y

theorem add_bin {n : Nat} {G : List Gate} {f g : Word n} (hG : Good n G) (b : Bool)
    (hF : Has G f) (hH : Has G g) :
    ∃ H, Grow n G H 1 ∧ Has H (fun i => binary b (f i) (g i)) := by
  obtain ⟨u,hu,hU⟩ := hF
  obtain ⟨v,hv,hV⟩ := hH
  let a : Gate := ⟨if b then .and else .or,[u,v]⟩
  refine ⟨G++[a],⟨⟨[a],rfl⟩,good_push hG a ?_ (by simp [a]) ?_,by simp⟩,?_⟩
  · cases b <;> simp [a]
  · intro j hj
    change j∈[u,v] at hj
    simp at hj
    rcases hj with rfl|rfl <;> assumption
  · refine ⟨n+G.length,by simp,fun x => ?_⟩
    have h := exec_new G (ins x) a
    rw [show (ins x).length = n by simp [ins]] at h
    rw [h]
    cases b <;> simp only [a,List.map_cons,List.map_nil,hU,hV,binary,Bool.false_eq_true,ite_false,
      ite_true,GateOp.eval,List.all_cons,List.any_cons,List.all_nil,List.any_nil,id_eq,
      Bool.or_false,Bool.and_true]

section Circuits

variable {n v p : Nat} {T : SimpleGraph (Fin v)} [DecidableRel T.Adj]

theorem edge_nets (hT : T.IsTree) (leaf : Fin n ↪ Fin v) (hN : 3≤n)
    (hL : ∀ i, T.degree (leaf i)=1) (hD : ∀ u, (∀ i, leaf i ≠ u) → T.degree u=3) :
    ∃ G : List Gate, Good n G ∧ G.length≤3*n-6 ∧ ∀ d : T.Dart, Has G (LeafCode leaf d) := by
  classical
  let rank (d : T.Dart) := (sideSet d).card
  let inner (d : T.Dart) := d.fst ∉ Leaves leaf
  have build (S : Finset T.Dart) (hS : ∀ d∈S, ∀ e, rank e<rank d → e∈S) :
      ∃ G, Good n G ∧ G.length≤(S.filter inner).card ∧ ∀ d∈S, Has G (LeafCode leaf d) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hS' : S.Nonempty
      · obtain ⟨d,hd,hmax⟩ := Finset.exists_max_image S rank hS'
        let A := S.erase d
        have hA : A ⊂ S := Finset.erase_ssubset hd
        have ha : ∀ q∈A, ∀ e, rank e<rank q → e∈A := by
          intro q hq e he
          have hq' := (Finset.mem_erase.mp hq).2
          exact Finset.mem_erase.mpr ⟨fun hef => by rw [hef] at he; exact (not_lt_of_ge (hmax q hq')) he,
            hS q hq' e he⟩
        obtain ⟨G,hG,hSize,hAvail⟩ := ih A hA ha
        by_cases hL' : d.fst ∈ Leaves leaf
        · obtain ⟨i,hi⟩ := (named_mem leaf d.fst).mp hL'
          have hV : Has G (LeafCode leaf d) := by
            apply has_congr (has_input G i)
            intro j
            apply Bool.eq_iff_iff.mpr
            rw [decide_eq_true_eq]
            change i=j ↔ cutState d (leaf j)=true
            rw [cutState_true]
            have hdeg : T.degree d.fst=1 := hi ▸ hL i
            have hEquiv := singleton_side hT (x := leaf j) hdeg d.adj
            change Side d (leaf j) ↔ leaf j=d.fst at hEquiv
            rw [hEquiv,← hi]
            exact ⟨fun h => congrArg leaf h.symm,fun h => (leaf.injective h).symm⟩
          refine ⟨G,hG,hSize.trans (Finset.card_le_card ?_),fun e he => ?_⟩
          · intro e he
            obtain ⟨h1,h2⟩ := Finset.mem_filter.mp he
            exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp h1).2,h2⟩
          · by_cases h : e=d
            · subst e; exact hV
            · exact hAvail e (Finset.mem_erase.mpr ⟨h,he⟩)
        · have hdeg := hD d.fst (fun i hi => hL' ((named_mem leaf _).mpr ⟨i,hi⟩))
          obtain ⟨a,b,ha,hb,hEq⟩ := fork_side hT d hdeg
          have hIn (e : T.Dart) (he : rank e < rank d) : e∈A :=
            Finset.mem_erase.mpr ⟨fun h => (ne_of_lt he) (congrArg rank h),hS d hd e he⟩
          obtain ⟨H,hH,hV⟩ := add_bin hG false (hAvail a (hIn _ ha)) (hAvail b (hIn _ hb))
          have hSize' : (A.filter inner).card+1=(S.filter inner).card := by
            have hMem : d∈S.filter inner := Finset.mem_filter.mpr ⟨hd,hL'⟩
            have e : A.filter inner = (S.filter inner).erase d := by
              ext x
              simp [A,and_left_comm,and_assoc]
            rw [e,Finset.card_erase_of_mem hMem]
            have := Finset.card_pos.mpr ⟨d,hMem⟩
            omega
          refine ⟨H,hH.legal,by have := hH.size; omega,fun e he => ?_⟩
          by_cases h : e=d
          · subst e
            exact has_congr hV (fun i => (hEq _ (fun h => hL' ((named_mem leaf _).mpr ⟨i,h⟩))).symm)
          · exact keep hH.isInit (hAvail e (Finset.mem_erase.mpr ⟨h,he⟩))
      · have hE : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hS'
        subst S
        exact ⟨[],good_empty n,by simp,by simp⟩
  obtain ⟨G,hG,hSize,hCode⟩ := build Finset.univ (by simp)
  refine ⟨G,hG,?_,fun d => hCode d (Finset.mem_univ _)⟩
  exact hSize.trans (innerDart_count hT leaf hN hL hD).le

theorem patch_pair {G : List Gate} {mask f q : Word n} (hG : Good n G) (b : Bool)
    (hM : Has G mask) (hN : Has G (fun i => !(mask i)))
    (hF : Has G f) (hNF : Has G (fun i => !(f i)))
    (h : ∀ i, q i=if mask i then b else f i) :
    ∃ H, Grow n G H 2 ∧ Has H q ∧ Has H (fun i => !(q i)) := by
  let A (i : Fin n) := if b then mask i else !(mask i)
  let B (i : Fin n) := if b then !(mask i) else mask i
  have hA : Has G A := by
    cases hB : b
    · simpa [A,hB] using hN
    · simpa [A,hB] using hM
  have hB' : Has G B := by
    cases hB : b
    · simpa [B,hB] using hM
    · simpa [B,hB] using hN
  obtain ⟨H,hH,hPos⟩ := add_bin hG (!b) hA hF
  obtain ⟨J,hJ,hNeg⟩ := add_bin hH.legal b (keep hH.isInit hB') (keep hH.isInit hNF)
  refine ⟨J,grow_trans hH hJ,has_congr (keep hJ.isInit hPos) ?_,has_congr hNeg ?_⟩ <;>
    intro i <;> rw [h] <;> cases h₀ : b <;> cases hm : mask i <;> simp [binary,A,B,h₀,hm]

theorem add_state (hT : T.IsTree) (leaf : Fin n ↪ Fin v) (root : Fin v) (s : Fin v → Bool)
    (hpos : 0 < (cuts T s).card) (G : List Gate) (hG : Good n G) (hCode : ∀ d : T.Dart, Has G (LeafCode leaf d)) :
    ∃ H, Grow n G H (2*((cuts T s).card-1)) ∧ Has H (fun i => s (leaf i)) ∧ Has H (fun i => !(s (leaf i))) := by
  classical
  induction s using WellFounded.induction (measure (fun s : Fin v → Bool => (cuts T s).card)).wf generalizing G with
  | h s ih =>
    by_cases hs : (cuts T s).card=1
    · obtain ⟨d,h⟩ := one_cut hT s hs
      have h₀ : Has G (fun i => s (leaf i)) := has_congr (hCode d) (fun i => (congrFun h _).symm)
      have h₁ : Has G (fun i => !(s (leaf i))) :=
        has_congr (hCode d.symm) (fun i => by rw [h]; exact cutState_symm hT d (leaf i))
      exact ⟨G,by simpa [hs] using grow_self hG,h₀,h₁⟩
    · obtain ⟨d,s',hDel,hEq⟩ := peel hT s hpos root
      have hLt : (cuts T s').card < (cuts T s).card := by omega
      have hp' : 0 < (cuts T s').card := by omega
      obtain ⟨H,hH,hF,hNF⟩ := ih s' hLt hp' G hG hCode
      have hM := keep hH.isInit (hCode d)
      have hNM : Has H (fun i => !(LeafCode leaf d i)) :=
        has_congr (keep hH.isInit (hCode d.symm)) (fun i => cutState_symm hT d (leaf i))
      obtain ⟨J,hJ,hP,hN⟩ := patch_pair hH.legal (s d.fst) hM hNM hF hNF (fun i => hEq (leaf i))
      exact ⟨J,by
        have he : 2*((cuts T s').card-1)+2 = 2*((cuts T s).card-1) := by omega
        rw [← he]
        exact grow_trans hH hJ,hP,hN⟩

theorem add_family (hT : T.IsTree) (leaf : Fin n ↪ Fin v) (root : Fin v) (state : Fin p → Fin v → Bool)
    (hN : ∀ j, 0 < (cuts T (state j)).card) (G : List Gate) (hG : Good n G)
    (hCode : ∀ d : T.Dart, Has G (LeafCode leaf d)) (S : Finset (Fin p)) :
    ∃ H, Grow n G H (∑ t ∈ S, 2*((cuts T (state t)).card-1)) ∧
      ∀ t∈S, Has H (fun i => state t (leaf i)) ∧ Has H (fun i => !(state t (leaf i))) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨G,by simpa using grow_self hG,by simp⟩
  | insert a S ha ih =>
    obtain ⟨H,hH,hGo⟩ := ih
    obtain ⟨J,hJ,hP,hN⟩ := add_state hT leaf root (state a) (hN a) H hH.legal (fun d => keep hH.isInit (hCode d))
    refine ⟨J,by simpa [Finset.sum_insert ha,Nat.add_comm] using grow_trans hH hJ,fun t ht => ?_⟩
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact ⟨hP,hN⟩
    · exact ⟨keep hJ.isInit (hGo t ht).1,keep hJ.isInit (hGo t ht).2⟩

def EdgeForm (leaf : Fin n ↪ Fin v) (f : Word n) : Prop :=
  ∃ s : Fin v → Bool, (cuts T s).card=1 ∧ ∀ i, f i=s (leaf i)

def Asks (leaf : Fin n ↪ Fin v) (state : Fin p → Fin v → Bool) (f : Word n) : Prop :=
  EdgeForm (T := T) leaf f ∨ ∃ t b, ∀ i, f i=Bool.xor (state t (leaf i)) b

def Serves (leaf : Fin n ↪ Fin v) (state : Fin p → Fin v → Bool) (C : Circuit) : Prop :=
  ∀ f, Asks (T := T) leaf state f → ∃ w < n+C.size, ∀ i : Fin n, (C.wires (ins i)).getD w false=f i

theorem upper (hT : T.IsTree) (leaf : Fin n ↪ Fin v) (state : Fin p → Fin v → Bool)
    (hN : 3≤n) (hL : ∀ i, T.degree (leaf i)=1) (hD : ∀ u, (∀ i, leaf i ≠ u) → T.degree u=3)
    (hS : ∀ t, ∃ i j, state t (leaf i) ≠ state t (leaf j)) :
    ∃ C : Circuit, Monotone2 C ∧ ReadsBack n C ∧ Serves (T := T) leaf state C ∧
      C.size ≤ (3*n-6)+∑ t : Fin p, 2*((cuts T (state t)).card-1) := by
  obtain ⟨G,hG,hSize,hCode⟩ := edge_nets hT leaf hN hL hD
  let root := leaf ⟨0,by omega⟩
  have hp (t : Fin p) : 0 < (cuts T (state t)).card := by
    obtain ⟨i,j,h⟩ := hS t
    exact nonconst_cuts hT _ ⟨leaf i,leaf j,h⟩
  obtain ⟨H,hH,hTaps⟩ := add_family hT leaf root state hp G hG hCode Finset.univ
  refine ⟨⟨H,0⟩,hH.legal.1,hH.legal.2,?_,?_⟩
  · intro f h
    change Has H f
    rcases h with ⟨s,hs,hf⟩|⟨t,b,ht⟩
    · obtain ⟨d,rfl⟩ := one_cut hT s hs
      exact has_congr (keep hH.isInit (hCode d)) (fun i => (hf i).symm)
    · have hj := hTaps t (Finset.mem_univ _)
      cases b
      · exact has_congr hj.1 (fun i => by simp [ht i])
      · exact has_congr hj.2 (fun i => by simp [ht i])
  · exact hH.size.trans (Nat.add_le_add_right hSize _)

def extraCode (leaf : Fin n ↪ Fin v) (state : Fin p → Fin v → Bool) (q : Fin p × Bool) : Word n :=
  fun i => Bool.xor (state q.1 (leaf i)) q.2

theorem extra_injective (leaf : Fin n ↪ Fin v) (state : Fin p → Fin v → Bool)
    (hN : 3≤n) (hDifferent : ∀ t t' : Fin p, t ≠ t' → ∀ b : Bool,
      ∃ i, state t (leaf i) ≠ Bool.xor (state t' (leaf i)) b) :
    Function.Injective (extraCode leaf state) := by
  rintro ⟨t,b⟩ ⟨t',b'⟩ he
  by_cases h : t=t'
  · subst t'
    let i : Fin n := ⟨0,by omega⟩
    have e : Bool.xor (state t (leaf i)) b=Bool.xor (state t (leaf i)) b' := congrFun he i
    have he' : b=b' := by cases hx : state t (leaf i) <;> simpa [hx] using e
    exact Prod.ext rfl he'
  · obtain ⟨i,hi⟩ := hDifferent t t' h (Bool.xor b' b)
    have e : Bool.xor (state t (leaf i)) b=Bool.xor (state t' (leaf i)) b' := congrFun he i
    have e' := congrArg (fun x => Bool.xor x b) e
    exact (hi (by simpa [Bool.xor_assoc] using e')).elim

theorem extra_not_edge (hT : T.IsTree) (leaf : Fin n ↪ Fin v) (state : Fin p → Fin v → Bool)
    (hNew : ∀ t, ¬ EdgeForm (T := T) leaf (fun i => state t (leaf i)))
    (d : T.Dart) (q : Fin p × Bool) : LeafCode leaf d ≠ extraCode leaf state q := by
  rintro he
  rcases q with ⟨t,b⟩
  apply hNew t
  cases b
  · refine ⟨cutState d,by simp [cutState_cuts hT],fun i => ?_⟩
    have e := congrFun he i
    simpa [LeafCode,extraCode] using e.symm
  · refine ⟨cutState d.symm,by simp [cutState_cuts hT],fun i => ?_⟩
    have e := congrFun he i
    rw [cutState_symm hT d]
    simp only [LeafCode,extraCode, Bool.xor_true] at e
    rw [e,Bool.not_not]

theorem lower (hT : T.IsTree) (leaf : Fin n ↪ Fin v) (state : Fin p → Fin v → Bool)
    (hN : 3≤n) (hL : ∀ i, T.degree (leaf i)=1) (hD : ∀ u, (∀ i, leaf i ≠ u) → T.degree u=3)
    (hNew : ∀ t, ¬ EdgeForm (T := T) leaf (fun i => state t (leaf i)))
    (hDifferent : ∀ t t' : Fin p, t ≠ t' → ∀ b : Bool, ∃ i, state t (leaf i) ≠ Bool.xor (state t' (leaf i)) b)
    (C : Circuit) (hC : Serves (T := T) leaf state C) :
    (3*n-6)+2*p≤C.size := by
  classical
  let A := Sum T.Dart (Fin p × Bool)
  let F : A → Word n := Sum.elim (LeafCode leaf) (extraCode leaf state)
  have hInj : Function.Injective F := by
    intro a b h
    cases a with
    | inl d =>
      cases b with
      | inl e => exact congrArg Sum.inl (leafCode_injective hT leaf hD h)
      | inr q => exact (extra_not_edge hT leaf state hNew d q h).elim
    | inr q =>
      cases b with
      | inl d => exact (extra_not_edge hT leaf state hNew d q h.symm).elim
      | inr q' => exact congrArg Sum.inr (extra_injective leaf state hN hDifferent h)
  have hAsk (a : A) : Asks (T := T) leaf state (F a) := by
    cases a with
    | inl d => exact Or.inl ⟨cutState d,by simp [cutState_cuts hT],fun _ => rfl⟩
    | inr q => exact Or.inr ⟨q.1,q.2,fun _ => rfl⟩
  have H (a : A) := hC (F a) (hAsk a)
  choose w hw he using H
  let enc (a : A) : Fin (n+C.size) := ⟨w a,hw a⟩
  have fenc : Function.Injective enc := by
    intro a b hab
    have e : w a=w b := congrArg Fin.val hab
    apply hInj
    funext i
    rw [← he a i,e,he b i]
  have hc := Fintype.card_le_of_injective enc fenc
  have hCard : Fintype.card A = (4*n-6)+p*2 := by
    simp [A,allDart_count hT leaf hL hD]
  rw [hCard,Fintype.card_fin] at hc
  omega

end Circuits

end PEqualNP.Outside.L_lib_2202_aux

theorem PEqualNP.Outside.L_lib_2202 :
    ∀ (n v p : ℕ) (T : SimpleGraph (Fin v)) [DecidableRel T.Adj]
    (leaf : Fin n ↪ Fin v) (state : Fin p → Fin v → Bool),
  3 ≤ n → T.IsTree → (∀ i, T.degree (leaf i) = 1) →
  (∀ u, (∀ i, leaf i ≠ u) → T.degree u = 3) →
  (∀ t, ∃ i j, state t (leaf i) ≠ state t (leaf j)) →
  let changes := fun (s : Fin v → Bool) => Finset.univ.sum fun u : Fin v =>
    (Finset.univ.filter fun w : Fin v => u < w ∧ T.Adj u w ∧ s u ≠ s w).card
  let edgeForm := fun (f : Fin n → Bool) =>
    ∃ s : Fin v → Bool, changes s = 1 ∧ ∀ i, f i = s (leaf i)
  let asks := fun (f : Fin n → Bool) => edgeForm f ∨
    ∃ t b, ∀ i, f i = Bool.xor (state t (leaf i)) b
  let serves := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    ∀ f, asks f → ∃ w < n + C.size, ∀ i : Fin n,
      (C.wires (List.ofFn (fun j : Fin n => decide (j = i)))).getD w false = f i
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack n C ∧ serves C ∧
    C.size ≤ (3*n - 6) + Finset.univ.sum (fun t => 2*(changes (state t) - 1))) ∧
  ((∀ t, ¬ edgeForm (fun i => state t (leaf i))) →
    (∀ t t' : Fin p, t ≠ t' → ∀ b : Bool, ∃ i, state t (leaf i) ≠ Bool.xor (state t' (leaf i)) b) →
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit, serves C → (3*n - 6) + 2*p ≤ C.size) := by
  intro n v p T hAdj leaf state hn ht hl hd hs
  dsimp only
  constructor
  · simpa only [PEqualNP.Outside.L_lib_2202_aux.Serves,PEqualNP.Outside.L_lib_2202_aux.Asks,
      PEqualNP.Outside.L_lib_2202_aux.EdgeForm,PEqualNP.Outside.L_lib_2202_aux.ins,
      PEqualNP.Outside.L_lib_2202_aux.cut_card] using
      PEqualNP.Outside.L_lib_2202_aux.upper ht leaf state hn hl hd hs
  · simpa only [PEqualNP.Outside.L_lib_2202_aux.Serves,PEqualNP.Outside.L_lib_2202_aux.Asks,
      PEqualNP.Outside.L_lib_2202_aux.EdgeForm,PEqualNP.Outside.L_lib_2202_aux.ins,
      PEqualNP.Outside.L_lib_2202_aux.cut_card] using
      PEqualNP.Outside.L_lib_2202_aux.lower ht leaf state hn hl hd
