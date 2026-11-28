import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9806.TriggerInterval

variable {X : Type} [Preorder X]

def NeedOn (target high : X → Prop) (x : X) := high x ∧ ¬ target x
def NeedOff (target low : X → Prop) (x : X) := target x ∧ ¬ low x
def Increasing (p : X → Prop) := ∀ ⦃x y⦄, x ≤ y → p x → p y

/-- Given both values of a monotone suffix's extra input, this is the exact
test for inserting the negation of a specific earlier wire. -/
theorem supplied (target low high trigger : X → Prop)
    (bracket : ∀ x, (low x → target x) ∧ (target x → high x)) :
    (∀ x, target x ↔ low x ∨ (high x ∧ ¬ trigger x)) ↔
    (∀ x, NeedOn target high x → trigger x) ∧
      (∀ x, NeedOff target low x → ¬ trigger x) := by
  classical
  constructor
  · intro wire
    constructor
    · rintro x ⟨hi,ng⟩
      by_contra no
      exact ng ((wire x).2 (Or.inr ⟨hi,no⟩))
    · rintro x ⟨yes,lo⟩
      exact ((wire x).1 yes).elim (fun h => (lo h).elim) And.right
  · rintro ⟨on_,off_⟩ x
    constructor
    · intro yes
      by_cases l : low x
      · exact Or.inl l
      · exact Or.inr ⟨(bracket x).2 yes,off_ x ⟨yes,l⟩⟩
    · rintro (l | ⟨h,nt⟩)
      · exact (bracket x).1 l
      · by_contra ng
        exact nt (on_ x ⟨h,ng⟩)

/-- The two clamped circuits admit some monotone trigger of unbounded cost
precisely when no forced-on row lies below a forced-off row. -/
theorem exists_trigger (target low high : X → Prop)
    (bracket : ∀ x, (low x → target x) ∧ (target x → high x)) :
    (∃ h : X → Prop, Increasing h ∧
      ∀ x, target x ↔ low x ∨ (high x ∧ ¬ h x)) ↔
    ∀ x y, x ≤ y → NeedOn target high x → NeedOff target low y → False := by
  classical
  constructor
  · rintro ⟨h,inc,wire⟩ x y le a b
    obtain ⟨on_,off_⟩ := (supplied target low high h bracket).1 wire
    exact off_ y b (inc le (on_ x a))
  · intro separate
    let h := fun y => ∃ x, x ≤ y ∧ NeedOn target high x
    refine ⟨h,?_,(supplied target low high h bracket).2 ⟨?_,?_⟩⟩
    · rintro x y le ⟨z,zx,yes⟩
      exact ⟨z,zx.trans le,yes⟩
    · exact fun x a => ⟨x,le_rfl,a⟩
    · rintro y b ⟨x,le,a⟩
      exact separate x y le a b


section Graphs

variable {V : Type} [DecidableEq V]

def Hits (edges : Set (Finset V)) (x : Finset V) : Prop :=
  ∃ e ∈ edges, e ⊆ x

/-- For a supergraph high clamp, the entire free-trigger problem is the
cross product of true edges and spurious edges, with arbitrary monotone low. -/
theorem union_table (E D : Set (Finset V)) (low : Finset V → Prop)
    (lowMono : Increasing low) (below : ∀ x, low x → Hits E x)
    (spurious : ∀ d ∈ D, ¬ Hits E d) :
    (∃ h : Finset V → Prop, Increasing h ∧ ∀ x,
      Hits E x ↔ low x ∨ ((Hits E x ∨ Hits D x) ∧ ¬ h x)) ↔
    ∀ e ∈ E, ∀ d ∈ D, low (e ∪ d) := by
  classical
  have bracket : ∀ x, (low x → Hits E x) ∧ (Hits E x → Hits E x ∨ Hits D x) :=
    fun x => ⟨below x,Or.inl⟩
  rw [exists_trigger (Hits E) low (fun x => Hits E x ∨ Hits D x) bracket]
  constructor
  · intro sep e he d hd
    by_contra hl
    exact sep d (e ∪ d) Finset.subset_union_right
      ⟨Or.inr ⟨d,hd,fun _ ha => ha⟩, spurious d hd⟩
      ⟨⟨e,he,Finset.subset_union_left⟩,hl⟩
  · rintro table x y hxy ⟨hx,hn⟩ ⟨⟨e,he,hey⟩,nlo⟩
    obtain ⟨d,hd,hdx⟩ := hx.resolve_left hn
    exact nlo (lowMono (Finset.union_subset hey (hdx.trans hxy)) (table e he d hd))


/-- An additive positive bypass around a masked supergraph can create higher
minterms in the low clamp. It cannot rescue a union of a missed edge and a
spurious dyad through the bypass. -/
theorem additiveBypass (E D C : Set (Finset V))
    (q : Finset V → Prop) (additive : ∀ x y, q (x ∪ y) → q x ∨ q y)
    (increasing : Increasing q) (sub : C ⊆ E)
    (spurious : ∀ d ∈ D, ¬ Hits E d)
    (sound : ∀ x, (Hits C x ∨ ((Hits E x ∨ Hits D x) ∧ q x)) → Hits E x)
    (signed : ∃ h : Finset V → Prop, Increasing h ∧ ∀ x, Hits E x ↔
        (Hits C x ∨ ((Hits E x ∨ Hits D x) ∧ q x)) ∨ ((Hits E x ∨ Hits D x) ∧ ¬ h x))
    (e f d : Finset V) (he : e ∈ E) (hd : d ∈ D)
    (missE : ¬ (Hits C e ∨ ((Hits E e ∨ Hits D e) ∧ q e)))
    (missF : ¬ Hits C f) :
    ∃ g ∈ E, g ⊆ e ∪ d ∧ g ≠ e ∧ g ≠ f := by
  let low := fun x => Hits C x ∨ ((Hits E x ∨ Hits D x) ∧ q x)
  have hm (S : Set (Finset V)) : Increasing (Hits S) := by
    rintro x y h ⟨a,ha,ax⟩
    exact ⟨a,ha,ax.trans h⟩
  have mon : Increasing low := by
    rintro x y le (cx | ⟨hx,qx⟩)
    · exact Or.inl (hm C le cx)
    · exact Or.inr ⟨hx.elim (fun z => Or.inl (hm E le z)) (fun z => Or.inr (hm D le z)),increasing le qx⟩
  have tab := (union_table E D low mon sound spurious).1 signed e he d hd
  have en : ¬ q e := fun v => missE (Or.inr ⟨Or.inl ⟨e,he,le_rfl⟩,v⟩)
  have dn : ¬ q d := fun v => spurious d hd (sound d (Or.inr ⟨Or.inr ⟨d,hd,le_rfl⟩,v⟩))
  have clean : Hits C (e ∪ d) := tab.elim id (fun a => ((additive e d a.2).elim en dn).elim)
  obtain ⟨g,hg,gs⟩ := clean
  refine ⟨g,sub hg,gs,?_,?_⟩
  · intro eq
    exact missE (Or.inl ⟨g,hg,by rw [eq]⟩)
  · intro eq
    exact missF ⟨g,hg,by rw [eq]⟩

theorem shoreAdditive (S x y : Finset V)
    (h : ∃ p ∈ S, p ∈ x ∪ y) :
    (∃ p ∈ S, p ∈ x) ∨ (∃ p ∈ S, p ∈ y) := by
  obtain ⟨p,hp,hxy⟩ := h
  exact (Finset.mem_union.mp hxy).elim (fun hx => Or.inl ⟨p,hp,hx⟩) (fun hy => Or.inr ⟨p,hp,hy⟩)
end Graphs

end PEqualNP.Outside.L_meta_9806.TriggerInterval
