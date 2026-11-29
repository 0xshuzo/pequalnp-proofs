import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9822_aux.Separation

section
variable {α β : Type} {le : α → α → Prop} {f r : α → β → Prop} {a : α → Prop}
theorem or_split (bot : α) (bottom : ∀ u, le bot u)
    (up : ∀ u v w, le u v → f u w → f v w)
    (down : ∀ u v w, le u v → r v w → r u w)
    (root : ∀ u w, f u w ↔ a u ∨ r u w) (u : α) (w : β) :
    f u w ↔ a u ∨ f bot w := by
  constructor
  · intro yes
    rcases (root u w).mp yes with h|h
    · exact Or.inl h
    · exact Or.inr ((root bot w).mpr (Or.inr (down bot u w (bottom u) h)))
  · rintro (h|h)
    · exact (root u w).mpr (Or.inl h)
    · exact up bot u w (bottom u) h

theorem and_split (top : α) (maximum : ∀ u, le u top)
    (up : ∀ u v w, le u v → f u w → f v w)
    (down : ∀ u v w, le u v → r v w → r u w)
    (root : ∀ u w, f u w ↔ a u ∧ r u w) (u : α) (w : β) :
    f u w ↔ a u ∧ f top w := by
  constructor
  · intro yes
    exact ⟨((root u w).mp yes).1, up u top w (maximum u) yes⟩
  · rintro ⟨au,ft⟩
    exact (root u w).mpr ⟨au, down u top w (maximum u) ((root top w).mp ft).2⟩

/-- Positive order in the target and reverse order inside each of two comparable fibers
collapse the result to a single independent Boolean signal. -/
theorem single_signal (bot top : α) (bottom : ∀ u, le bot u) (maximum : ∀ u, le u top)
    (signal : α → Bool) (signalUp : ∀ u v, le u v → signal u = true → signal v = true)
    (up : ∀ u v w, le u v → f u w → f v w)
    (downOn : ∀ u v w, le u v → signal u = signal v → f v w → f u w)
    (u : α) (w : β) : f u w ↔ f (if signal u then top else bot) w := by
  cases e : signal u with
  | false =>
      have eb : signal bot = false := by
        cases q : signal bot with
        | false => rfl
        | true => have bad := signalUp bot u (bottom u) q; rw [e] at bad; cases bad
      exact ⟨downOn bot u w (bottom u) (eb.trans e.symm), up bot u w (bottom u)⟩
  | true =>
      have et := signalUp u top (maximum u) e
      exact ⟨up u top w (maximum u), downOn u top w (maximum u) (e.trans et.symm)⟩

end
end PEqualNP.Outside.L_meta_9822_aux.Separation
