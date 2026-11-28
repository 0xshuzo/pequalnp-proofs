import PEqualNP.Defs

namespace PEqualNP.Outside.HelperDelta9838
open Finset
variable {V : Type} [DecidableEq V]

/-- With one Boolean helper, missing a true neighbor and a helper-sensitive
nonneighbor produces identical local signals on two rows requiring different
selector behavior. -/
theorem collision {V A : Type} (zero : Bool) (singleton : V → Bool)
    (privateView : V → A) (atZero : A) (response : A → Bool → (Bool → Bool))
    (r s : V) (hr : privateView r = atZero) (hs : privateView s = atZero)
    (changeR : singleton r ≠ zero) (changeS : singleton s ≠ zero)
    (need : response (privateView r) (singleton r) ≠
      response (privateView s) (singleton s)) : False := by
  have same : singleton r = singleton s := by
    cases zero <;> cases er : singleton r <;> cases es : singleton s <;> simp_all
  exact need (by rw [hr,hs,same])

theorem soleWinner (D A B : Finset V) (sparse : (A ∩ B).card ≤ 1)
    (fa : D.card + 1 < 2 * (D ∩ A).card)
    (fb : D.card + 1 < 2 * (D ∩ B).card) : False := by
  have hu : (D ∩ A) ∪ (D ∩ B) ⊆ D := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact (mem_inter.mp h).1
    · exact (mem_inter.mp h).1
  have hi : (D ∩ A) ∩ (D ∩ B) ⊆ A ∩ B := by
    intro x hx
    obtain ⟨x1,x2⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_inter.mp x1).2,(mem_inter.mp x2).2⟩
  have h := card_union_add_card_inter (D ∩ A) (D ∩ B)
  have h1 := card_le_card hu
  have h2 := card_le_card hi
  omega

/-- A site saving more than the charge for its helper occurrence must
contain a strict majority of the helper's sensitive singleton points. -/
theorem profitable (D A L : Finset V)
    (missed : A \ L ⊆ D) (other : D \ A ⊆ L)
    (gain : L.card + 1 < A.card) : D.card + 1 < 2*(D ∩ A).card := by
  have m : A \ L ⊆ D ∩ A := by
    intro p hp
    exact mem_inter.mpr ⟨missed hp,(mem_sdiff.mp hp).1⟩
  have dis : Disjoint (A ∩ L) (D \ A) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (mem_sdiff.mp hq).2 (mem_inter.mp hp).1
  have inside : (A ∩ L) ∪ (D \ A) ⊆ L := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact (mem_inter.mp h).2
    · exact other h
  have sum := card_le_card inside
  rw [card_union_of_disjoint dis] at sum
  have h1 := card_le_card m
  have h2 := card_sdiff_add_card_inter A L
  have h3 := card_sdiff_add_card_inter D A
  omega

end PEqualNP.Outside.HelperDelta9838
