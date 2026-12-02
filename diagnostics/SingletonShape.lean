import Mathlib
import PEqualNP.Defs

namespace CrownSingles17394
abbrev V := Fin 8
def edge (i j : V) : Bool := decide (i.val / 4 = j.val / 4 ∧ i.val % 4 ≠ j.val % 4)
def nbr (R : Finset V) (j : V) := R.filter (fun i => edge i j = true)
def thin (R : Finset V) : Finset V := Finset.univ.filter (fun j => (nbr R j).card ≤ 1)
theorem symmetric : ∀ i j : V, edge i j = edge j i := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem localBoard : ∀ R : Finset V, 5 ≤ R.card → 3 ≤ (thin R).card →
    ∃ i ∈ R, ((thin R).filter (fun j => edge i j = false)).card ≤ 1 := by decide +kernel

theorem upper (R S : Finset V) (big : 3 ≤ S.card) (one : S ⊆ thin R)
    (other : ∀ i ∈ R, (nbr S i).card ≤ 1) : R.card ≤ 4 := by
  by_contra! h
  obtain ⟨i,hi,n⟩ := localBoard R h (big.trans (Finset.card_le_card one))
  have cover : S ⊆ (thin R).filter (fun j => edge i j = false) ∪ nbr S i := by
    intro j hj
    cases e : edge i j with
    | false => exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨one hj,e⟩)
    | true => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,(symmetric j i).trans e⟩)
  have ss := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have lim := other i hi
  omega

theorem matched {A : Type} (dual : A → A) (di : Function.Injective dual) (R S : Finset V)
    (a b : V → A) (ai : Set.InjOn a (R : Set V)) (bi : Set.InjOn b (S : Set V))
    (pos : ∀ i ∈ R, ∀ j ∈ S, edge i j = true → dual (a i) = b j)
    (big : 3 ≤ S.card) : R.card ≤ 4 := by
  apply upper R S big
  · intro j hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,Finset.card_le_one.mpr ?_⟩
    intro u hu v hv
    obtain ⟨ur,ue⟩ := Finset.mem_filter.mp hu
    obtain ⟨vr,ve⟩ := Finset.mem_filter.mp hv
    exact ai ur vr (di ((pos u ur j hj ue).trans (pos v vr j hj ve).symm))
  · intro i hi
    apply Finset.card_le_one.mpr
    intro u hu v hv
    obtain ⟨us,ue⟩ := Finset.mem_filter.mp hu
    obtain ⟨vs,ve⟩ := Finset.mem_filter.mp hv
    exact bi us vs ((pos i hi u us ((symmetric i u).trans ue)).symm.trans
      (pos i hi v vs ((symmetric i v).trans ve)))
end CrownSingles17394
