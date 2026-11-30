import PEqualNP.Defs

namespace WalshCross
open Finset

theorem simultaneous {J : Type} [Fintype J] [DecidableEq J]
    (S T : Finset J) (z : J) (zs : z ∉ S) (zt : z ∉ T)
    (mass : Fintype.card J ≤ S.card + T.card) : ∃ j ∈ S, j ∈ T := by
  classical
  by_contra! h
  have dis : Disjoint S T := Finset.disjoint_left.mpr h
  have sub : S ∪ T ⊆ (univ : Finset J).erase z := by
    intro j hj
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact (mem_union.mp hj).elim zs zt
  have hh := card_le_card sub
  rw [card_union_of_disjoint dis, card_erase_of_mem (mem_univ z), card_univ] at hh
  have pos : 0 < Fintype.card J := by
    letI : Nonempty J := ⟨z⟩
    exact Fintype.card_pos
  omega

/-- Two half-sized disagreement sets must meet if every row is zero at one column. -/
theorem differences {I J : Type} [Fintype J] [DecidableEq J]
    (f : I → J → Bool) (z : J) (zero : ∀ i, f i z = false)
    (n : Nat) (width : Fintype.card J = 2*n)
    (half : ∀ i i', i ≠ i' → (univ.filter fun j => f i j ≠ f i' j).card = n)
    (a b c d : I) (ab : a ≠ b) (cd : c ≠ d) :
    ∃ j, f a j ≠ f b j ∧ f c j ≠ f d j := by
  classical
  obtain ⟨j,h,k⟩ := simultaneous (univ.filter fun j => f a j ≠ f b j)
    (univ.filter fun j => f c j ≠ f d j) z (by simp [zero]) (by simp [zero])
    (by rw [half _ _ ab,half _ _ cd,width]; omega)
  exact ⟨j,(mem_filter.mp h).2,(mem_filter.mp k).2⟩
end WalshCross
