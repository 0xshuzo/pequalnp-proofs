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
    tauto
  · left
    have hc : ((p.raw ∪ q.raw) ∩ r).Nonempty := c.mpr (Or.inl hp)
    ext v
    have no : ¬ (v ∈ q.raw ∧ v ∈ r) := fun h => hq ⟨v,h⟩
    simp only [proj, if_pos hc, if_pos hp, merge, Set.mem_inter_iff, Set.mem_union]
    tauto
  · right; left
    have hc : ((p.raw ∪ q.raw) ∩ r).Nonempty := c.mpr (Or.inr hq)
    ext v
    have no : ¬ (v ∈ p.raw ∧ v ∈ r) := fun h => hp ⟨v,h⟩
    simp only [proj, if_pos hc, if_pos hq, merge, Set.mem_inter_iff, Set.mem_union]
    tauto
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

theorem simulate {α β : Type} {op : α → α → α} {out : β → β → β}
    {base : Set α} {base' : Set β} (f : α → β)
    (hb : ∀ x ∈ base, f x ∈ base')
    (law : ∀ a b, f (op a b) = f a ∨ f (op a b) = f b ∨ f (op a b) = out (f a) (f b))
    {n : Nat} {S : Set α} (h : Build op base n S) :
    ∃ k T, k ≤ n ∧ Build out base' k T ∧ ∀ x ∈ S, f x ∈ T := by
  induction h with
  | start => exact ⟨0,base',le_rfl,.start,hb⟩
  | @step n S old a b ha hb' ih =>
    obtain ⟨k,T,hk,build,has⟩ := ih
    rcases law a b with l | l | l
    · refine ⟨k,T,by omega,build,?_⟩
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | already
      · simpa only [l] using has a ha
      · exact has x already
    · refine ⟨k,T,by omega,build,?_⟩
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | already
      · simpa only [l] using has b hb'
      · exact has x already
    · refine ⟨k+1,insert (out (f a) (f b)) T,by omega,.step build (has a ha) (has b hb'),?_⟩
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | already
      · exact Set.mem_insert_iff.mpr (Or.inl l)
      · exact Set.mem_insert_iff.mpr (Or.inr (has x already))

end PriorityBank
