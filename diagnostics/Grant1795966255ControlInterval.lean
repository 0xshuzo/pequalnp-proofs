import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9753.ControlInterval
variable {X : Type} [Preorder X]
def Up (p : X → Prop) := ∀ ⦃x y⦄, x ≤ y → p x → p y
def works (target off on ctrl : X → Prop) := ∀ x, target x ↔ (ctrl x ∧ on x) ∨ (¬ctrl x ∧ off x)
def mismatch (target run : X → Prop) (x : X) := ¬(target x ↔ run x)
def possible (target off on : X → Prop) :=
  ∀ x y, mismatch target off x → mismatch target on y → ¬x ≤ y

theorem need {f p q c : X → Prop} (w : works f p q c) {x : X} :
    (mismatch f p x → c x) ∧ (mismatch f q x → ¬c x) := by
  classical
  constructor
  · intro bad
    by_contra h
    exact bad (by simpa [h] using w x)
  · intro bad h
    exact bad (by simpa [h] using w x)

theorem interval (f p q : X → Prop) :
    (∃ c, Up c ∧ works f p q c) ↔ possible f p q := by
  classical
  constructor
  · rintro ⟨c,inc,w⟩ x y hp hq le
    exact (need w).2 hq (inc le ((need w).1 hp))
  · intro ok
    let c := fun y => ∃ x, x ≤ y ∧ mismatch f p x
    refine ⟨c,?_,?_⟩
    · intro x y le
      rintro ⟨a,ax,bad⟩
      exact ⟨a,ax.trans le,bad⟩
    · intro x
      by_cases hx : c x
      · have same : f x ↔ q x := by
          by_contra bad
          obtain ⟨a,le,off⟩ := hx
          exact ok a x off bad le
        simpa [hx] using same
      · have same : f x ↔ p x := by
          by_contra bad
          exact hx ⟨x,le_rfl,bad⟩
        simpa [hx] using same

/-- A signed supplier may depend on all raw coordinates. A negative port
guarded by g is inert whenever its every active state extends a target-zero
state with g already true. -/
theorem inert {f g b : X → Prop} (inc : Up b)
    (legal : ∀ x, g x → ¬b x → f x)
    (down : ∀ x, g x → ∃ y, y ≤ x ∧ g y ∧ ¬f y) :
    ∀ x, g x → b x := by
  classical
  intro x gx
  obtain ⟨y,yx,gy,fy⟩ := down x gx
  apply inc yx
  by_contra by0
  exact fy (legal y gy by0)

end PEqualNP.Outside.L_meta_9753.ControlInterval
