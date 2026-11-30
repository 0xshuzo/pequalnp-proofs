import Mathlib
namespace ForcedStars
variable {P Q T : Type}
def sound (E : P → Q → Prop) (left : T → P → Prop) (right : T → Q → Prop) : Prop :=
  ∀ (x : P → Prop) (y : Q → Prop),
    (∀ t, (∃ a, x a ∧ left t a) ∨ (∃ b, y b ∧ right t b)) →
      ∃ a b, x a ∧ y b ∧ E a b
def full (E : P → Q → Prop) (left : T → P → Prop) (right : T → Q → Prop) (p : P) : Prop :=
  ∀ q, E p q → ∀ t, left t p ∨ right t q
theorem forced {E : P → Q → Prop} {left : T → P → Prop} {right : T → Q → Prop}
    (S : sound E left right) {p : P} (paid : full E left right p) :
    ∃ t, ¬ left t p ∧ (∀ q, right t q ↔ E p q) ∧
      ∀ z, full E left right z → (∃ q, E z q ∧ ¬ E p q) → left t z := by
  classical
  have h : ¬ (∀ t, left t p ∨ ∃ b, ¬ E p b ∧ right t b) := by
    intro allhit
    obtain ⟨a,b,ha,hb,hab⟩ := S (fun a => a = p) (fun b => ¬ E p b) (fun t => by
      rcases allhit t with row | col
      · exact Or.inl ⟨p,rfl,row⟩
      · exact Or.inr col)
    subst a
    exact hb hab
  push_neg at h
  obtain ⟨t,miss,clean⟩ := h
  have eqv : ∀ q, right t q ↔ E p q := by
    intro q
    constructor
    · intro yes
      by_contra bad
      exact clean q bad yes
    · intro edge
      exact (paid q edge t).resolve_left miss
  refine ⟨t,miss,eqv,?_⟩
  intro z hz ex
  obtain ⟨q,ez,nonedge⟩ := ex
  exact (hz q ez t).resolve_right (fun v => nonedge ((eqv q).mp v))
end ForcedStars
