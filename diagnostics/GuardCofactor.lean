import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9838.GuardCofactor

def join {α : Type} (R X : α → Prop) : Prop := ∃ i, R i ∧ X i

def extendAt {α : Type} (X : α → Prop) (i : α) : α → Prop :=
  fun j => X j ∨ j = i

/-- If the closed cofactor of a shared monotone guard is a strictly
smaller OR, opening that guard preserves the entire output. -/
theorem removeGuard {α : Type} (T U : α → Prop)
    (K D : (α → Prop) → Prop)
    (mono : ∀ X Y : α → Prop, (∀ a, X a → Y a) → K X → K Y)
    (sub : ∀ a, U a → T a) (missing : ∃ a, T a ∧ ¬ U a)
    (correct : ∀ X, (join U X ∨ (¬ K X ∧ D X)) ↔ join T X)
    (X : α → Prop) : (join U X ∨ D X) ↔ join T X := by
  classical
  constructor
  · rintro (hu | hd)
    · obtain ⟨i,ui,xi⟩ := hu
      exact ⟨i,sub i ui,xi⟩
    · by_contra ht
      have kx : K X := by
        by_contra nk
        exact ht ((correct X).mp (Or.inr ⟨nk,hd⟩))
      obtain ⟨i,ti,ui⟩ := missing
      let Y := extendAt X i
      have ky : K Y := mono X Y (fun _ x => Or.inl x) kx
      have ty : join T Y := ⟨i,ti,Or.inr rfl⟩
      rcases (correct Y).mpr ty with uy | h
      · obtain ⟨j,uj,hj⟩ := uy
        rcases hj with xj | ji
        · exact ht ⟨j,sub j uj,xj⟩
        · exact ui (ji ▸ uj)
      · exact h.1 ky
  · intro t
    rcases (correct X).mpr t with u | h
    · exact Or.inl u
    · exact Or.inr h.2

/-- A whole bank can open the same guard, with no change in any
component that has a proper OR closed cofactor. -/
theorem simultaneous {α ι : Type} (T U : ι → α → Prop)
    (K : (α → Prop) → Prop) (D : ι → (α → Prop) → Prop)
    (mono : ∀ X Y : α → Prop, (∀ a, X a → Y a) → K X → K Y)
    (sub : ∀ j a, U j a → T j a)
    (missing : ∀ j, ∃ a, T j a ∧ ¬ U j a)
    (correct : ∀ j X, (join (U j) X ∨ (¬ K X ∧ D j X)) ↔ join (T j) X)
    (j : ι) (X : α → Prop) :
    (join (U j) X ∨ D j X) ↔ join (T j) X :=
  removeGuard (T j) (U j) K (D j) mono (sub j) (missing j) (correct j) X

end PEqualNP.Outside.L_meta_9838.GuardCofactor
