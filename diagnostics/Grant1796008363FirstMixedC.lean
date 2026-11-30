import Mathlib
namespace PriorityBank
variable {V : Type}
structure Sig (V : Type) where
  raw : Set V
  tag : Bool

def merge (p q : Sig V) : Sig V := ⟨p.raw ∪ q.raw, p.tag || q.tag⟩

noncomputable def proj (r : Set V) (u : V) (mark : Bool) (p : Sig V) : Set V := by
  classical
  exact if (p.raw ∩ r).Nonempty then p.raw ∩ r
    else p.raw ∪ {v | v = u ∧ mark = true ∧ p.tag = true}

theorem unionOrAlias (r : Set V) (u : V) (m : Bool) (p q : Sig V) :
    proj r u m (merge p q) = proj r u m p ∨
    proj r u m (merge p q) = proj r u m q ∨
    proj r u m (merge p q) = proj r u m p ∪ proj r u m q := by
  classical
  have c : ((merge p q).raw ∩ r).Nonempty ↔ (p.raw ∩ r).Nonempty ∨ (q.raw ∩ r).Nonempty := by
    constructor
    · rintro ⟨v, hv, hr⟩
      rcases hv with hp | hq
      · exact Or.inl ⟨v,hp,hr⟩
      · exact Or.inr ⟨v,hq,hr⟩
    · rintro (⟨v,hp,hr⟩ | ⟨v,hq,hr⟩)
      · exact ⟨v,Or.inl hp,hr⟩
      · exact ⟨v,Or.inr hq,hr⟩
  by_cases hp : (p.raw ∩ r).Nonempty <;> by_cases hq : (q.raw ∩ r).Nonempty
  · right; right
    have hc : ((p.raw ∪ q.raw) ∩ r).Nonempty := c.mpr (Or.inl hp)
    ext v
    simp only [proj, if_pos hc, if_pos hp, if_pos hq, merge, Set.mem_inter_iff, Set.mem_union]
    split <;> rename_i chosen
    · simp only [Set.mem_inter_iff, Set.mem_union]
      tauto
    · exact False.elim (chosen hc)
  · left
    have hc : ((p.raw ∪ q.raw) ∩ r).Nonempty := c.mpr (Or.inl hp)
    ext v
    have no : ¬ (v ∈ q.raw ∧ v ∈ r) := fun h => hq ⟨v,h⟩
    simp only [proj, if_pos hc, if_pos hp, merge, Set.mem_inter_iff, Set.mem_union]
    split <;> rename_i chosen
    · simp only [Set.mem_inter_iff, Set.mem_union]
      tauto
    · exact False.elim (chosen hc)
  · right; left
    have hc : ((p.raw ∪ q.raw) ∩ r).Nonempty := c.mpr (Or.inr hq)
    ext v
    have no : ¬ (v ∈ p.raw ∧ v ∈ r) := fun h => hp ⟨v,h⟩
    simp only [proj, if_pos hc, if_pos hq, merge, Set.mem_inter_iff, Set.mem_union]
    split <;> rename_i chosen
    · simp only [Set.mem_inter_iff, Set.mem_union]
      tauto
    · exact False.elim (chosen hc)
  · right; right
    have hc : ¬ ((p.raw ∪ q.raw) ∩ r).Nonempty := fun h => (c.mp h).elim hp hq
    ext v
    simp only [proj, if_neg hc, if_neg hp, if_neg hq, merge, Set.mem_union, Set.mem_setOf_eq,
      Bool.or_eq_true]
    tauto

inductive Build {α : Type} (op : α → α → α) (base : Set α) : Nat → Set α → Prop
  | start : Build op base 0 base
  | step {n : Nat} {S : Set α} (old : Build op base n S) {a b : α}
      (ha : a ∈ S) (hb : b ∈ S) : Build op base (n+1) (insert (op a b) S)

theorem paid_marker {α β : Type} {op : α → α → α} {out : β → β → β}
    {base : Set α} {base' : Set β} (f : α → β) (M : α → Prop)
    (baseMap : ∀ x ∈ base, f x ∈ base') (baseClear : ∀ x ∈ base, ¬M x)
    (law : ∀ a b, f (op a b) = f a ∨ f (op a b) = f b ∨ f (op a b) = out (f a) (f b))
    (first : ∀ a b, ¬ M a → ¬ M b → M (op a b) → f (op a b) = f a ∨ f (op a b) = f b)
    {n : Nat} {S : Set α} (old : Build op base n S) :
    ∃ k T, k ≤ n ∧ Build out base' k T ∧ (∀ x ∈ S, f x ∈ T) ∧
      ((∃ x ∈ S, M x) → k < n) := by
  classical
  induction old with
  | start =>
    refine ⟨0,base',le_rfl,.start,baseMap,?_⟩
    rintro ⟨x,hx,marked⟩
    exact False.elim (baseClear x hx marked)
  | @step n S pr a b ha hb ih =>
    obtain ⟨k,T,bound,made,has,strict⟩ := ih
    by_cases al : f (op a b) = f a ∨ f (op a b) = f b
    · refine ⟨k,T,by omega,made,?_,fun _ => by omega⟩
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl|rs
      · rcases al with e|e
        · rw [e]; exact has a ha
        · rw [e]; exact has b hb
      · exact has x rs
    · have eq : f (op a b) = out (f a) (f b) := by
        rcases law a b with h|h|h
        · exact (al (Or.inl h)).elim
        · exact (al (Or.inr h)).elim
        · exact h
      refine ⟨k+1,insert (out (f a) (f b)) T,by omega,.step made (has a ha) (has b hb),?_,?_⟩
      · intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl|rs
        · exact Set.mem_insert_iff.mpr (Or.inl eq)
        · exact Set.mem_insert_iff.mpr (Or.inr (has x rs))
      · rintro ⟨x,hx,mx⟩
        have prev : ∃ y ∈ S, M y := by
          rcases Set.mem_insert_iff.mp hx with rfl|xs
          · by_contra missing
            have na : ¬M a := fun ma => missing ⟨a,ha,ma⟩
            have nb : ¬M b := fun mb => missing ⟨b,hb,mb⟩
            exact al (first a b na nb mx)
          · exact ⟨x,xs,mx⟩
        have := strict prev
        omega

def mixed (p : Sig V) : Prop := p.tag = true ∧ p.raw.Nonempty

theorem eraseTag (r : Set V) (u : V) (p q : Sig V) :
    p.raw = q.raw → proj r u false p = proj r u false q := by
  classical
  intro e
  simp [proj,e]

theorem mixed_first (r : Set V) (u : V) (p q : Sig V)
    (np : ¬mixed p) (nq : ¬mixed q) (both : mixed (merge p q)) :
    proj r u false (merge p q) = proj r u false p ∨
    proj r u false (merge p q) = proj r u false q := by
  have tag : p.tag = true ∨ q.tag = true := by
    have e := both.1
    simpa [merge] using e
  rcases tag with ptag|qtag
  · have empty : p.raw = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun v hv => np ⟨ptag,v,hv⟩)
    right
    apply eraseTag
    simp [merge,empty]
  · have empty : q.raw = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun v hv => nq ⟨qtag,v,hv⟩)
    left
    apply eraseTag
    simp [merge,empty]

theorem erase_one {r : Set V} {u : V} {base S : Set (Sig V)} {dest : Set (Set V)}
    {n : Nat} (bank : Build merge base n S)
    (raw : ∀ x ∈ base, proj r u false x ∈ dest) (clear : ∀ x ∈ base, ¬mixed x)
    (used : ∃ x ∈ S, mixed x) :
    ∃ k T, k < n ∧ Build (fun a b : Set V => a ∪ b) dest k T ∧
      ∀ x ∈ S, proj r u false x ∈ T := by
  obtain ⟨k,T,_,h,coverage,strict⟩ := paid_marker (proj r u false) mixed raw clear
    (unionOrAlias r u false) (mixed_first r u) bank
  exact ⟨k,T,strict used,h,coverage⟩
end PriorityBank
