import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9838.SerialCut

def hits {α : Type} (U X : α → Prop) := ∃ a, U a ∧ X a

/-- Private atoms allow every input vector, including overlapping OR inputs
provided that every input has at least one private raw coordinate. -/
theorem private_surject {α ι : Type} (U : ι → α → Prop) (a : ι → α)
    (privateAtoms : ∀ j k, U j (a k) ↔ j = k) (desired : ι → Prop) :
    ∃ X, ∀ j, hits (U j) X ↔ desired j := by
  refine ⟨fun x => ∃ k, desired k ∧ x = a k, ?_⟩
  intro j
  constructor
  · rintro ⟨x,ux,k,dk,rfl⟩
    exact ((privateAtoms j k).mp ux).symm ▸ dk
  · intro dj
    exact ⟨a j,(privateAtoms j j).mpr rfl,j,dj,rfl⟩

/-- Even with arbitrary binary opcodes, an essential three-way disjunction
can only be read from the first two wires through their OR or its negation. -/
theorem serial_join (p q : Bool → Bool → Bool)
    (c : ∀ a b e, q (p a b) e = (a || b || e)) (a b : Bool) :
    p a b = (if p false false then !(a || b) else (a || b)) := by
  have z := c false false false
  have o := c true true false
  have m := c a b false
  cases s : p false false <;> cases t : p true true <;>
    cases u : p a b <;> cases a <;> cases b <;> simp_all

end PEqualNP.Outside.L_meta_9838.SerialCut
