import PEqualNP.Defs
namespace FourSites8949
open Finset
theorem rectangle {A B : Type*} [DecidableEq A] [DecidableEq B] (X : Finset A) (Y : Finset B)
    (F : Finset (A × B)) (sub : F ⊆ X ×ˢ Y)
    (sq : ∀ i j a b, i ≠ j → a ≠ b →
      ¬((i,a)∈F ∧ (i,b)∈F ∧ (j,a)∈F ∧ (j,b)∈F))
    (lo : 0 < X.card + Y.card) (small : X.card + Y.card ≤ 4) :
    F.card < X.card+Y.card := by
  classical
  have bounds : F.card ≤ X.card*Y.card := by simpa using card_le_card sub
  have arith : ∀ x y : Fin 5, 0<x.val+y.val → x.val+y.val≤4 → x.val=2 ∧ y.val=2 ∨ x.val*y.val<x.val+y.val := by decide
  obtain eq | low := arith ⟨X.card,by omega⟩ ⟨Y.card,by omega⟩ lo small
  · obtain ⟨hx,hy⟩ := eq
    change X.card=2 at hx
    change Y.card=2 at hy
    by_contra! dense
    have all : F = X ×ˢ Y := Finset.eq_of_subset_of_card_le sub (by simpa [hx,hy] using dense)
    obtain ⟨i,ix,j,jx,ij⟩ := Finset.one_lt_card.mp (show 1<X.card by omega)
    obtain ⟨a,ay,b,bY,ab⟩ := Finset.one_lt_card.mp (show 1<Y.card by omega)
    apply sq i j a b ij ab
    simp [all,ix,jx,ay,bY]
  · exact bounds.trans_lt low
end FourSites8949
