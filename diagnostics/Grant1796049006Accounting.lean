import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17645

theorem sum_card_charge {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (S : Finset α) (I : Finset ι) (F : ι → Finset α)
    (un : S = I.biUnion F) (large : ∀ i ∈ I, 2 ≤ (F i).card)
    (dis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (F i) (F j)) :
    (∑ i ∈ I, ((F i).card - 1)) + I.card = S.card := by
  classical
  have count : (I.biUnion F).card = ∑ i ∈ I, (F i).card :=
    Finset.card_biUnion (fun i hi j hj h => dis i hi j hj h)
  calc
    _ = ∑ i ∈ I, (((F i).card - 1) + 1) := by simp [Finset.sum_add_distrib]
    _ = ∑ i ∈ I, (F i).card := Finset.sum_congr rfl fun i hi => by have := large i hi; omega
    _ = S.card := by rw [un, count]

theorem exact_price {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (U S : Finset α) (J I : Finset ι) (F : ι → Finset α) (p : ℕ)
    (bal : S.card + J.card = U.card + I.card)
    (un : S = I.biUnion F) (large : ∀ i ∈ I, 2 ≤ (F i).card)
    (dis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (F i) (F j)) :
    ((∑ i ∈ I, ((F i).card - 1)) ≤ p) ↔ U.card ≤ J.card + p := by
  have := sum_card_charge S I F un large dis
  omega

end PEqualNP.Outside.L_meta_17645
