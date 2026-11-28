import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10007.LastPartition

variable {P T K : Type*}

def Conflict (need illegal : P → T → Prop) (p q : P) : Prop :=
  (∃ l, need p l ∧ illegal q l) ∨ (∃ l, need q l ∧ illegal p l)

/-- After an arbitrary bank is frozen, the remaining row partition is exactly
a coloring problem on points. Each point can receive one complementary box. -/
theorem finish (need illegal : P → T → Prop) (c : P → K) :
    (∃ C : K → T → Prop,
       (∀ p l, need p l → C (c p) l) ∧
       (∀ p l, C (c p) l → ¬ illegal p l)) ↔
    (∀ p q, Conflict need illegal p q → c p ≠ c q) := by
  constructor
  · rintro ⟨C, covered, legal⟩ p q h eq
    rcases h with ⟨l, hp, hq⟩ | ⟨l, hq, hp⟩
    · have u := covered p l hp
      rw [eq] at u
      exact legal q l u hq
    · have u := covered q l hq
      rw [← eq] at u
      exact legal p l u hp
  · intro proper
    refine ⟨fun k l => ∃ p, c p = k ∧ need p l, ?_, ?_⟩
    · intro p l h
      exact ⟨p,rfl,h⟩
    · rintro q l ⟨p, eq, hp⟩ hq
      exact proper p q (Or.inl ⟨l,hp,hq⟩) eq

/-- Every uncovered flag creates six or fewer explicit forbidden color mates
on the projective board. A clique immediately forces distinct final boxes. -/
theorem injected (need illegal : P → T → Prop) (c : P → K) (C : K → T → Prop)
    (cover : ∀ p l, need p l → C (c p) l)
    (legal : ∀ p l, C (c p) l → ¬ illegal p l) {J : Type*} (xs : J → P)
    (hits : ∀ i j, i ≠ j → Conflict need illegal (xs i) (xs j)) :
    Function.Injective (fun i => c (xs i)) := by
  have h := (finish need illegal c).mp ⟨C,cover,legal⟩
  intro i j e
  by_contra ne
  exact h _ _ (hits _ _ ne) e

end PEqualNP.Outside.L_meta_10007.LastPartition
