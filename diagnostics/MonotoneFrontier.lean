import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743.MonotoneFrontier

/-- A monotone continuation of a partially labeled truth table exists
precisely when a positive code is never coordinatewise below a negative code. -/
theorem criterion {ι α β : Type} (P : α → ι → Prop) (N : β → ι → Prop) :
    (∃ f : (ι → Prop) → Prop,
      (∀ x y, (∀ j, x j → y j) → f x → f y) ∧
      (∀ a, f (P a)) ∧ (∀ b, ¬ f (N b))) ↔
    ∀ a b, ∃ j, P a j ∧ ¬ N b j := by
  classical
  constructor
  · rintro ⟨f,m,yes,no⟩ a b
    by_contra h
    apply no b
    apply m (P a) (N b) _ (yes a)
    intro j p
    by_contra n
    exact h ⟨j,p,n⟩
  · intro h
    refine ⟨fun x => ∃ a, ∀ j, P a j → x j, ?_, ?_, ?_⟩
    · rintro x y xy ⟨a,ax⟩
      exact ⟨a,fun j p => xy j (ax j p)⟩
    · intro a
      exact ⟨a,fun _ p => p⟩
    · rintro b ⟨a,ab⟩
      obtain ⟨j,p,n⟩ := h a b
      exact n (ab j p)

def sep (positive negative : Bool) : Bool := positive && !negative
def gate (join a b : Bool) : Bool := if join then a || b else a && b

/-- Exactly the lost separating comparisons at one physical merge, allowing
each operand to remain live for arbitrary future gates. All other separators
are represented by ext. -/
theorem lost : ∀ (join a b c d keepA keepB ext : Bool),
    let x := sep a c
    let y := sep b d
    let before := ext || x || y
    let after := ext || (keepA && x) || (keepB && y) ||
      sep (gate join a b) (gate join c d)
    (before && !after) =
      ((!ext) &&
        ((x && !y && !keepA && (if join then d else !b)) ||
         (y && !x && !keepB && (if join then c else !a)))) := by decide

end PEqualNP.Outside.L_meta_9743.MonotoneFrontier
