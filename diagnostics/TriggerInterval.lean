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

end PEqualNP.Outside.L_meta_9806.TriggerInterval
