import PEqualNP.Defs

namespace MixedProxy
open Finset

theorem common {α : Type*} [DecidableEq α] (M x y : Finset α) (l g : ℕ)
    (hg : 1≤g) (hx : x.card=l) (hy : y.card=l+g) (near : (x\y).card=1)
    (safe : x∩M ⊆ y) :
    ∃ E : Finset α, E ⊆ (y\ x)∩M ∧
      E.card=(((y\x)∩M).card-g) ∧ (x∪E).card≤l+g ∧
      l ≤ (y \ (((y\x)∩M)\E)).card ∧
      (x∪E)∩M = (y \ (((y\x)∩M)\E))∩M ∧
      (x∪E) \ (y \ (((y\x)∩M)\E)) = x\y := by
  classical
  let D := (y\x)∩M
  have hs := Finset.card_sdiff_add_card_inter x y
  have ht := Finset.card_sdiff_add_card_inter y x
  rw [Finset.inter_comm y x] at ht
  have bd : D.card≤g+1 := (Finset.card_le_card (Finset.inter_subset_left : D⊆y\x)).trans (by omega)
  obtain ⟨E,sub,sz⟩ := Finset.exists_subset_card_eq (Nat.sub_le D.card g)
  have xe : Disjoint x E := Finset.disjoint_left.mpr (fun p px pe =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp (sub pe)).1).2 px)
  have dy : D\E ⊆ y := fun p hp =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp).1).1).1
  have ss : (D\E).card = D.card-E.card := Finset.card_sdiff_of_subset sub
  have sy : (y\(D\E)).card = y.card-(D\E).card := Finset.card_sdiff_of_subset dy
  refine ⟨E,sub,sz,?_,?_,?_,?_⟩
  · rw [Finset.card_union_of_disjoint xe]; omega
  · change l≤(y\(D\E)).card; omega
  · ext p
    have hsub : p∈E → (p∈y ∧ p∉x) ∧ p∈M := fun he => by
      have hd := Finset.mem_inter.mp (sub he)
      exact ⟨Finset.mem_sdiff.mp hd.1,hd.2⟩
    have hx' : p∈x ∧ p∈M → p∈y := fun h => safe (Finset.mem_inter.mpr h)
    simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_sdiff]
    tauto
  · ext p
    have hsub : p∈E → (p∈y ∧ p∉x) ∧ p∈M := fun he => by
      have hd := Finset.mem_inter.mp (sub he)
      exact ⟨Finset.mem_sdiff.mp hd.1,hd.2⟩
    simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_sdiff]
    tauto
end MixedProxy
