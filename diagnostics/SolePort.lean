import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9755.SolePort

variable {V : Type} [DecidableEq V]
def one (A z : Finset V) : Prop := ∃ a ∈ A, a ∈ z
def target (base : Finset V → Prop) (A z : Finset V) (x : Prop) :=
  base z ∨ (x ∧ one A z)
def inc (q : Finset V → Prop) := ∀ ⦃x y⦄, x ⊆ y → q x → q y

/-- Exact envelope for the other input to the sole OR reader of a raw
vertex. The suffix may use arbitrary other wires depending only on z. -/
theorem soleOr (base q : Finset V → Prop) (A : Finset V) (mq : inc q) :
    (∃ post : Finset V → Prop → Prop, ∀ z x, target base A z x ↔ post z (x ∨ q z)) ↔
      ∀ z, q z → ∀ a ∈ A, base (insert a z) := by
  classical
  constructor
  · rintro ⟨post,works⟩ z hq a ha
    let y := insert a z
    have qy : q y := mq (Finset.subset_insert a z) hq
    have eqy : (True ∨ q y) = (False ∨ q y) := propext (by tauto)
    have pos : target base A y True := Or.inr ⟨True.intro,a,ha,Finset.mem_insert_self a z⟩
    have keep := (works y True).1 pos
    rw [eqy] at keep
    exact ((works y False).2 keep).elim id (fun h => h.1.elim)
  · intro clears
    refine ⟨target base A,?_⟩
    intro z x
    constructor
    · rintro (b | ⟨hx,ha⟩)
      · exact Or.inl b
      · exact Or.inr ⟨Or.inl hx,ha⟩
    · rintro (b | ⟨hx,ha⟩)
      · exact Or.inl b
      · rcases hx with hx | hq
        · exact Or.inr ⟨hx,ha⟩
        · obtain ⟨a,ain,az⟩ := ha
          exact Or.inl (by simpa only [Finset.insert_eq_of_mem az] using clears z hq a ain)

/-- For a sole AND reader on a simple graph, every raw neighbor already
forces the positive partner. This lower envelope is sufficient. -/
theorem soleAnd (base q : Finset V → Prop) (A : Finset V) (mq : inc q)
    (zero : ∀ a∈A, ¬ base {a}) :
    (∃ post : Finset V → Prop → Prop, ∀ z x, target base A z x ↔ post z (x ∧ q z)) ↔
      ∀ z, one A z → q z := by
  classical
  constructor
  · rintro ⟨post,works⟩ z ⟨a,ha,az⟩
    have qa : q {a} := by
      by_contra no
      have eqy : (True ∧ q {a}) = (False ∧ q {a}) := propext (by tauto)
      have pos : target base A {a} True := Or.inr ⟨True.intro,a,ha,Finset.mem_singleton_self a⟩
      have keep := (works {a} True).1 pos
      rw [eqy] at keep
      exact ((works {a} False).2 keep).elim (zero a ha) (fun h => h.1.elim)
    exact mq (Finset.singleton_subset_iff.mpr az) qa
  · intro covers
    refine ⟨target base A,?_⟩
    intro z x
    constructor
    · rintro (b | ⟨hx,ha⟩)
      · exact Or.inl b
      · exact Or.inr ⟨⟨hx,covers z ha⟩,ha⟩
    · rintro (b | ⟨hx,ha⟩)
      · exact Or.inl b
      · exact Or.inr ⟨hx.1,ha⟩

end PEqualNP.Outside.L_meta_9755.SolePort
