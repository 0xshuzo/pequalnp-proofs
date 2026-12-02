import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_5060.Overlap
variable {P L I : Type*} [Fintype P] [Fintype L] [Fintype I] [DecidableEq P] [DecidableEq L] [DecidableEq I]
def tags {V : Type*} [Fintype V] (R : V → Finset I) (i : I) := Finset.univ.filter fun p => i∈R p
theorem count (R : P → Finset I) (S : L → Finset I) (E : Finset (P×L)) (X : Finset P) (Y : Finset L)
    (edge : ∀ e∈E, (R e.1 ∩ S e.2).Nonempty)
    (left : ∀ p∈X, (R p).card=3) (right : ∀ l∈Y, (S l).card=3)
    (unionCap : ∀ p∈X,∀ l∈Y, (p,l)∉E → (R p∪S l).card ≤ 5) :
    E.card + (X.card*Y.card-(E ∩ X.product Y).card) ≤
      ∑ i : I,(tags R i).card*(tags S i).card := by
  classical
  let T := X.product Y
  let K (i : I) := (tags R i).product (tags S i)
  have joined (e : P×L) (out : e∉E) (inside : e∈T) : (R e.1 ∩ S e.2).Nonempty := by
    obtain ⟨px,ly⟩ := Finset.mem_product.mp inside
    have cap:=unionCap e.1 px e.2 ly out
    have sum:=Finset.card_union_add_card_inter (R e.1) (S e.2)
    rw [left _ px,right _ ly] at sum
    exact Finset.card_pos.mp (by omega)
  have cover : E∪T ⊆ Finset.univ.biUnion K := by
    intro e he
    have hit : (R e.1∩S e.2).Nonempty := by
      by_cases yes : e∈E
      · exact edge e yes
      · exact joined e yes ((Finset.mem_union.mp he).resolve_left yes)
    obtain ⟨i,ir,il⟩ := (show ∃ i,i∈R e.1 ∧ i∈S e.2 from by
      obtain ⟨i,mem⟩ := hit
      exact ⟨i,Finset.mem_inter.mp mem⟩)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ir⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,il⟩⟩⟩
  have large := Finset.card_le_card cover
  have upper := Finset.card_biUnion_le (s:=Finset.univ) (t:=K)
  have card : T.card=X.card*Y.card := Finset.card_product _ _
  have union := Finset.card_union_add_card_inter E T
  have sub : (E∩T).card≤T.card := Finset.card_le_card Finset.inter_subset_right
  have cost : (∑ i : I, (K i).card)=∑ i : I,(tags R i).card*(tags S i).card := by
    simp only [K,Finset.card_product]
  change E.card+(X.card*Y.card-(E∩T).card) ≤ _
  rw [←cost]
  omega
end PEqualNP.Outside.L_meta_5060.Overlap
