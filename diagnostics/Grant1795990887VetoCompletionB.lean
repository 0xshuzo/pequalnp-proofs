import PEqualNP.Defs

namespace FanoVetoCompletion
variable {X : Type*} [Preorder X]

def shield (f d : X → Prop) (x : X) : Prop :=
  ∀ y, x ≤ y → f y → d y

theorem shield_mono (f d : X → Prop) {x y : X} (xy : x ≤ y) :
    shield f d x → shield f d y := by
  intro h z yz
  exact h z (le_trans xy yz)

/-- The canonical monotone veto is the entire upward-closed shield. Any
admissible monotone veto may be enlarged to this set without harming an
already masked positive or introducing a false output. -/
theorem exact_iff (f d q : X → Prop) :
    (∃ v : X → Prop, (∀ ⦃x y⦄, x ≤ y → v x → v y) ∧
      ∀ x, f x ↔ d x ∨ (q x ∧ ¬v x)) ↔
    (∀ x, d x → f x) ∧ (∀ x, f x → ¬d x → q x) ∧
    (∀ x y, x ≤ y → ¬f x → f y → ¬d y → ¬q x) := by
  classical
  constructor
  · rintro ⟨v,mono,h⟩
    refine ⟨fun x dx => (h x).2 (Or.inl dx), ?_, ?_⟩
    · intro x fx nd
      exact (((h x).1 fx).resolve_left nd).1
    · intro x y xy nx fy nd qx
      have ny := (((h y).1 fy).resolve_left nd).2
      exact nx ((h x).2 (Or.inr ⟨qx,fun vx => ny (mono xy vx)⟩))
  · rintro ⟨safe,yes,no⟩
    refine ⟨shield f d,fun {_ _} xy => shield_mono f d xy,?_⟩
    intro x
    constructor
    · intro fx
      by_cases dx : d x
      · exact Or.inl dx
      · exact Or.inr ⟨yes x fx dx, fun sh => dx (sh x le_rfl fx)⟩
    · rintro (dx | ⟨qx,ns⟩)
      · exact safe x dx
      · by_contra nx
        apply ns
        intro y xy fy
        by_contra nd
        exact no x y xy nx fy nd qx

/-- For an edge-generated target, it is enough to look at the result of
adding the two endpoints of one edge to a negative assignment. -/
theorem edge_escape {V : Type*} (edges : Set (Set V)) (d : Set V → Prop)
    (mono : ∀ ⦃s t⦄, s ⊆ t → d s → d t) (x : Set V) :
    (∃ y, x ⊆ y ∧ (∃ e ∈ edges, e ⊆ y) ∧ ¬ d y) ↔
    ∃ e ∈ edges, ¬ d (x ∪ e) := by
  constructor
  · rintro ⟨y,xy,⟨e,he,ey⟩,nd⟩
    exact ⟨e,he,fun h => nd (mono (Set.union_subset xy ey) h)⟩
  · rintro ⟨e,he,nd⟩
    exact ⟨x ∪ e, Set.subset_union_left, ⟨e,he,Set.subset_union_right⟩,nd⟩
end FanoVetoCompletion
