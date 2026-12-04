import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9755_aux.SignedFootprint

structure Clause (V : Type*) where
  pos : V → Prop
  neg : V → Prop

def Clause.Holds {V : Type*} (c : Clause V) (x : V → Prop) : Prop :=
  (∃ i, c.pos i ∧ x i) ∨ ∃ i, c.neg i ∧ ¬ x i

def side {V I : Type*} (c : I → Bool → Clause V) (x : V → Prop) : Prop :=
  ∃ j, (c j false).Holds x ∧ (c j true).Holds x

theorem rise {V : Type*} {c : Clause V} {x : V → Prop} {v : V}
    (cold : ¬ c.Holds x) (hot : c.Holds (fun i => x i ∨ i = v)) : c.pos v := by
  rcases hot with ⟨i,hi,hold | rfl⟩ | ⟨i,hi,h⟩
  · exact (cold (Or.inl ⟨i,hi,hold⟩)).elim
  · exact hi
  · exact (cold (Or.inr ⟨i,hi,fun hh => h (Or.inl hh)⟩)).elim

theorem cube {V I : Type*} (c : I → Bool → Clause V) (x : V → Prop)
    (cold : ¬ side c x) (hot : ∀ v, ¬ x v → side c (fun i => x i ∨ i=v)) :
    ∃ choice : I → Bool, ∀ v, x v ↔ ∀ j, ¬ (c j (choice j)).pos v := by
  classical
  let choice (j : I) := if (c j false).Holds x then true else false
  have off (j : I) : ¬ (c j (choice j)).Holds x := by
    by_cases h : (c j false).Holds x
    · simpa [choice,h] using (show ¬ (c j true).Holds x from fun hh => cold ⟨j,h,hh⟩)
    · simpa [choice,h] using h
  refine ⟨choice,fun v => ⟨?_,?_⟩⟩
  · intro hx j hp
    exact off j (Or.inl ⟨v,hp,hx⟩)
  · intro hall
    by_contra hv
    obtain ⟨j,hl,hr⟩ := hot v hv
    have selected : (c j (choice j)).Holds (fun i => x i ∨ i=v) := by
      cases e : choice j
      · exact hl
      · exact hr
    exact hall j (rise (off j) selected)

theorem atIntersection {V I : Type*} (c d : I → Bool → Clause V) (x : V → Prop)
    (cold : ¬ (side c x ∧ side d x))
    (hot : ∀ v, ¬ x v → side c (fun i => x i ∨ i=v) ∧ side d (fun i => x i ∨ i=v)) :
    (∃ e : I → Bool, ∀ v, x v ↔ ∀ j, ¬ (c j (e j)).pos v) ∨
    (∃ e : I → Bool, ∀ v, x v ↔ ∀ j, ¬ (d j (e j)).pos v) := by
  classical
  by_cases hc : side c x
  · exact Or.inr (cube d x (fun hd => cold ⟨hc,hd⟩) (fun v hv => (hot v hv).2))
  · exact Or.inl (cube c x hc (fun v hv => (hot v hv).1))

end PEqualNP.Outside.L_meta_9755_aux.SignedFootprint
