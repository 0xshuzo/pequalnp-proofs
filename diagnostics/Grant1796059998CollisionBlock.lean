import PEqualNP.Defs

namespace CollisionBlock
/-- The number of flags in a threshold-two block, retaining the only name if unique. -/
inductive State (F : Type) where
  | empty
  | one (f : F)
  | many

def change {F : Type} [DecidableEq F] (u : F) : State F → Bool
  | .empty => false
  | .one v => decide (u ≠ v)
  | .many => true

theorem four {F J : Type} [DecidableEq F] (a b c d : F)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (state : J → State F) (outer : J → Bool → Bool) (target : F → J → Bool)
    (agree : ∀ u j, target u j = outer j (change u (state j)))
    (cross : ∃ j, target a j ≠ target b j ∧ target c j ≠ target d j) : False := by
  obtain ⟨j,hab,hcd⟩ := cross
  simp only [agree] at hab hcd
  cases h : state j with
  | empty => simp [h,change] at hab
  | many => simp [h,change] at hab
  | one z =>
    by_cases ha : a = z
    · subst z
      simp [h,change,Ne.symm ac,Ne.symm ad] at hcd
    · by_cases hb : b = z
      · subst z
        simp [h,change,Ne.symm bc,Ne.symm bd] at hcd
      · simp [h,change,ha,hb] at hab

/-- When two flags live in different blocks, no threshold-two output fires. -/
theorem different {B F : Type} [DecidableEq F] (block : F → B) (p q : F)
    (diff : block p ≠ block q) (i : B) :
    ¬ ∃ a ∈ ({p,q} : Finset F), ∃ b ∈ ({p,q} : Finset F),
      a ≠ b ∧ block a = i ∧ block b = i := by
  rintro ⟨a,ha,b,hb,ne,hai,hbi⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> grind
end CollisionBlock
