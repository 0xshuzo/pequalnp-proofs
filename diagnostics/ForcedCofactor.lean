import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9838.ForcedCofactor

variable {X : Type} [Preorder X]

/-- On the upward cone of every spurious row of the saturated product, the
positive branch of a single signed correction has to do all the remaining work.
Its gate network may be shared with the trigger. -/
theorem masked_face (target outside rect repair trigger : X → Prop)
    (up : ∀ ⦃x y⦄, x ≤ y → trigger x → trigger y)
    (correct : ∀ x, target x ↔ outside x ∨
      (rect x ∧ (repair x ∨ ¬trigger x)))
    {d : X} (spurious : ¬ target d) (hit : rect d) :
    ∀ x, d ≤ x → ¬ outside x → rect x → (target x ↔ repair x) := by
  classical
  have td : trigger d := by
    by_contra hd
    exact spurious ((correct d).2 (Or.inr ⟨hit,Or.inr hd⟩))
  intro x dx out rx
  constructor
  · intro tx
    rcases (correct x).1 tx with o | ⟨_,r | t⟩
    · exact (out o).elim
    · exact r
    · exact (t (up dx td)).elim
  · exact fun r => (correct x).2 (Or.inr ⟨rx,Or.inl r⟩)

/-- Distinct Boolean sections require distinct messages even with an arbitrary
decoder and arbitrary nonuniform Boolean precomputation on each shore. -/
theorem injective_messages {R C M N : Type} (f : R → C → Bool)
    (left : R → M) (right : C → N) (decode : M → N → Bool)
    (works : ∀ r c, f r c = decode (left r) (right c))
    (separate : ∀ ⦃r s⦄, r ≠ s → ∃ c, f r c ≠ f s c) :
    Function.Injective left := by
  intro r s eq
  by_contra diff
  obtain ⟨c,h⟩ := separate diff
  exact h (by rw [works,works,eq])

end PEqualNP.Outside.L_meta_9838.ForcedCofactor
