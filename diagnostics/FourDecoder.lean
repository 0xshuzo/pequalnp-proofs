import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9838.FourDecoder

def hits {α : Type} (U X : α → Prop) := ∃ a, U a ∧ X a

/-- Arbitrary decoding of linear tests into a linear output gives an OR
cover of that output by source tests contained in it. -/
theorem cover {α ι : Type} (L : ι → α → Prop) (T : α → Prop)
    (decode : (ι → Prop) → Prop)
    (ok : ∀ X, decode (fun j => hits (L j) X) ↔ hits T X) (a : α) :
    T a ↔ ∃ j, L j a ∧ ∀ b, L j b → T b := by
  classical
  constructor
  · intro ta
    by_contra none
    let X : α → Prop := fun b => ¬ T b
    let Y : α → Prop := fun b => X b ∨ b = a
    have eqv : (fun j => hits (L j) X) = (fun j => hits (L j) Y) := by
      funext j
      apply propext
      constructor
      · rintro ⟨b,lb,xb⟩
        exact ⟨b,lb,Or.inl xb⟩
      · rintro ⟨b,lb,xb | eq⟩
        · exact ⟨b,lb,xb⟩
        · subst b
          by_contra absent
          apply none
          refine ⟨j,lb,?_⟩
          intro c lc
          by_contra tc
          exact absent ⟨c,lc,tc⟩
    have yes : decode (fun j => hits (L j) Y) := (ok Y).mpr ⟨a,ta,Or.inr rfl⟩
    rw [← eqv] at yes
    obtain ⟨b,tb,ntb⟩ := (ok X).mp yes
    exact ntb tb
  · rintro ⟨j,la,sub⟩
    exact sub a la

/-- The two fixed pair sums suffice to merge any selected subset of four
source sets in one further binary gate, apart from pair outputs crossing
the split, which also take one gate. -/
theorem four_menu (a b c d : Bool) :
    ∃ p q : Fin 7, ∀ A B C D : Bool,
      ((a && A) || (b && B) || (c && C) || (d && D)) =
      ((![false,A,B,C,D,A || B,C || D] : Fin 7 → Bool) p ||
       (![false,A,B,C,D,A || B,C || D] : Fin 7 → Bool) q) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end PEqualNP.Outside.L_meta_9838.FourDecoder
