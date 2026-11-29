import PEqualNP.Defs

namespace FanoFallingRail
variable {X : Type*} [Preorder X]
def RailMono (read : X → Prop → Prop) :=
  ∀ {x y : X} {u v : Prop}, x ≤ y → (u → v) → read x u → read y v

/-- A path from a rejected input to an accepted, unmasked input forces the
internal pivot to change from false to true, even with arbitrary fan-out. -/
theorem crosses (target outer tap : X → Prop) (read : X → Prop → Prop)
    (mono : RailMono read)
    (works : ∀ x, target x ↔ (outer x ∨ ¬read x (¬tap x)))
    {x y : X} (xy : x ≤ y) (reject : ¬target x)
    (accept : target y) (clear : ¬outer y) : ¬tap x ∧ tap y := by
  classical
  have rx : read x (¬tap x) := by
    by_contra n
    exact reject ((works x).2 (Or.inr n))
  have ny : ¬read y (¬tap y) := ((works y).1 accept).resolve_left clear
  constructor
  · intro tx
    exact ny (mono xy (fun h => False.elim (h tx)) rx)
  · by_contra ty
    exact ny (mono xy (fun _ => ty) rx)

/-- Wherever every negative input has an unmasked positive extension,
the original positive tap replaces the whole doubly negated arm. -/
theorem bypass (target outer tap : X → Prop) (read : X → Prop → Prop)
    (mono : RailMono read) (works : ∀ x, target x ↔ (outer x ∨ ¬read x (¬tap x)))
    (bottom : X) (bot : ∀ x, bottom ≤ x) (zero : ¬target bottom)
    (escape : ∀ x, ¬target x → ∃ y, x ≤ y ∧ target y ∧ ¬outer y) :
    ∀ x, target x ↔ outer x ∨ tap x := by
  classical
  intro x
  constructor
  · intro on
    by_cases hx : outer x
    · exact Or.inl hx
    · exact Or.inr (crosses target outer tap read mono works (bot x) zero on hx).2
  · rintro (paid | tx)
    · exact (works x).2 (Or.inl paid)
    · by_contra off
      obtain ⟨y,xy,positive,clear⟩ := escape x off
      exact (crosses target outer tap read mono works xy off positive clear).1 tx

theorem unmasked (target tap : X → Prop) (read : X → Prop → Prop)
    (mono : RailMono read) (works : ∀ x, target x ↔ ¬read x (¬tap x))
    (lo hi : X) (bot : ∀ x, lo ≤ x) (top : ∀ x, x ≤ hi)
    (zero : ¬target lo) (one : target hi) : ∀ x, target x ↔ tap x := by
  have w : ∀ x, target x ↔ False ∨ ¬read x (¬tap x) := by simpa using works
  have b := bypass target (fun _ => False) tap read mono w lo bot zero
    (fun x _ => ⟨hi,top x,one,id⟩)
  simpa using b
end FanoFallingRail
