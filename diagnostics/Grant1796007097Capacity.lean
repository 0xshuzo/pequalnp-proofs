import PEqualNP.Defs

namespace Trial17147.Capacity

open Finset

-- A branch keeps precisely the rows on which its selected operand agrees with the AND.
theorem asymmetric {R : Type*} [Fintype R] [DecidableEq R] {A B : Finset R}
    (rows : Fintype.card R = 234)
    (left : (Finset.univ \ (A \ B)).card ≤ 128)
    (right : (Finset.univ \ (B \ A)).card ≤ 128) :
    106 ≤ A.card ∧ A.card ≤ 128 ∧ 106 ≤ B.card ∧ B.card ≤ 128 ∧
      106 ≤ (A \ B).card ∧ 106 ≤ (B \ A).card := by
  have q₁ := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (A \ B))
  have q₂ := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (B \ A))
  rw [Finset.card_univ, rows] at q₁ q₂
  have ab := Finset.card_le_card (Finset.sdiff_subset : A \ B ⊆ A)
  have ba := Finset.card_le_card (Finset.sdiff_subset : B \ A ⊆ B)
  have a : A ⊆ Finset.univ \ (B \ A) := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (Finset.mem_sdiff.mp h).2 hi⟩
  have b : B ⊆ Finset.univ \ (A \ B) := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (Finset.mem_sdiff.mp h).2 hi⟩
  have hc:= Finset.card_le_card a
  have hd:= Finset.card_le_card b
  omega

theorem firstAnd {R : Type*} [Fintype R] [DecidableEq R] (rows : Fintype.card R = 234)
    (admissible : Finset R → Prop) (A B : Finset R)
    (rawA : admissible A) (rawB : admissible B)
    (geometry : ∀ U V, admissible U → admissible V → 106 ≤ U.card → U.card ≤ 128 →
       106 ≤ V.card → V.card ≤ 128 → (U \ V).card < 106) :
    128 < (Finset.univ \ (A \ B)).card ∨ 128 < (Finset.univ \ (B \ A)).card := by
  by_contra! h
  obtain ⟨ha,ha',hb,hb',hab,_⟩ := asymmetric rows h.1 h.2
  exact (Nat.not_lt_of_ge hab) (geometry A B rawA rawB ha ha' hb hb')

end Trial17147.Capacity
