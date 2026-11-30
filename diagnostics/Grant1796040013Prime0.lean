import PEqualNP.Defs

namespace Grant1796040013.Prime
variable {V I : Type*} [Fintype V] [DecidableEq V]

def active (N X : Finset V) : Prop := ∃ p ∈ N, p ∈ X

theorem exactFactor (N : Finset V) (G : I → Finset V → Prop)
    (incr : ∀ i X Y, X ⊆ Y → G i X → G i Y)
    (eqn : ∀ X, (∀ i, G i X) ↔ active N X) :
    ∃ i, ∀ X, G i X ↔ active N X := by
  classical
  let neg := Finset.univ \ N
  have off : ¬ active N neg := by
    rintro ⟨p, hp, hq⟩
    exact (Finset.mem_sdiff.mp hq).2 hp
  have negPart : ∃ i, ¬G i neg := by
    by_contra! allOn
    exact off ((eqn neg).mp allOn)
  obtain ⟨i,hi⟩ := negPart
  refine ⟨i, fun X => ⟨?_,fun h => (eqn X).mpr h i⟩⟩
  intro hx
  by_contra no
  apply hi (incr i X neg ?_ hx)
  intro p hp
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hn => no ⟨p,hn,hp⟩⟩

/-- A guard selected by one path cannot also occur on a path whose
    neighborhood has two marks but intersects the first in at most one. -/
theorem exclusion (A B : Finset V) (two : 2 ≤ A.card)
    (linear : (A ∩ B).card ≤ 1)
    (dom : ∀ X, active A X → active B X) : False := by
  have sub : A ⊆ A ∩ B := by
    intro p hp
    obtain ⟨q,hq,eq⟩ := dom {p} ⟨p,hp,Finset.mem_singleton_self _⟩
    have qeq : q = p := Finset.mem_singleton.mp eq
    exact Finset.mem_inter.mpr ⟨hp,qeq ▸ hq⟩
  have := Finset.card_le_card sub
  omega

/-- If two marks begin firing with the exceptional line off, monotonicity
    forbids the same wire from being dark outside the second neighborhood
    after that line is switched on. -/
theorem charts (A B S : Finset V) (g : Bool → Finset V → Prop)
    (cross : ∀ X Y, X ⊆ Y → g false X → g true Y)
    (marks : ∀ p ∈ S, g false {p}) (inside : S ⊆ A)
    (two : 2 ≤ S.card) (linear : (A ∩ B).card ≤ 1)
    (dark : ¬g true (Finset.univ \ B)) : False := by
  classical
  have sub : S ⊆ A ∩ B := by
    intro p hp
    refine Finset.mem_inter.mpr ⟨inside hp, ?_⟩
    by_contra outside
    apply dark (cross {p} _ ?_ (marks p hp))
    exact Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,outside⟩)
  have := Finset.card_le_card sub
  omega

end Grant1796040013.Prime
