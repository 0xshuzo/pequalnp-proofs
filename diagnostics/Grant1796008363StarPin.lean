import PEqualNP.Defs

namespace Grant9743.StarPin
variable {V : Type} (E : V → V → Prop) (right : V → Prop) (u : V)

/-- The largest independent input supported on the center and its opposite
nonneighbors misses an entire factor of every safe conjunction of raw ORs. -/
theorem point {I : Type} (F : I → V → Prop)
    (center : ¬right u) (none : ∀ a b, right a → right b → ¬E a b)
    (loopless : ¬E u u) (symm : ∀ a b, E a b → E b a)
    (safe : ∀ x : V → Prop, (∀ i, ∃ v, F i v ∧ x v) → ∃ a b, E a b ∧ x a ∧ x b)
    (escaping : V → Prop) (hit : ∀ v, escaping v → ∀ i, F i u ∨ F i v) :
    ∃ i, ¬ F i u ∧ (∀ v, escaping v → F i v) ∧ ∀ v, right v → F i v → E u v := by
  classical
  let x : V → Prop := fun v => v=u ∨ right v ∧ ¬E u v
  have indep : ¬ ∃ a b, E a b ∧ x a ∧ x b := by
    rintro ⟨a,b,ab,ha,hb⟩
    rcases ha with rfl|⟨ra,na⟩ <;> rcases hb with rfl|⟨rb,nb⟩
    · exact loopless ab
    · exact nb ab
    · exact na (symm _ _ ab)
    · exact none _ _ ra rb ab
  have absent : ¬ ∀ i, ∃ v, F i v ∧ x v := fun h => indep (safe x h)
  push_neg at absent
  obtain ⟨i,missing⟩ := absent
  have off : ¬F i u := fun hu => missing u hu (Or.inl rfl)
  refine ⟨i,off,fun v hv => (hit v hv i).resolve_left off,?_⟩
  intro v rv fv
  by_contra non
  exact missing v fv (Or.inr ⟨rv,non⟩)

end Grant9743.StarPin
