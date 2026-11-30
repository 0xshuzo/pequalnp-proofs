import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17647

theorem overlap_loss {ι α : Type} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (F : ι → Finset α) {i j : ι}
    (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) (hit : (F i ∩ F j).Nonempty) :
    (I.biUnion F).card + 1 ≤ ∑ k ∈ I, (F k).card := by
  classical
  let R := (I.erase i).biUnion F
  have uj : j ∈ I.erase i := Finset.mem_erase.mpr ⟨ne.symm,hj⟩
  have other : F j ⊆ R := fun _ he => Finset.mem_biUnion.mpr ⟨j,uj,he⟩
  obtain ⟨e,he⟩ := hit
  have dup : 0 < (F i ∩ R).card := Finset.card_pos.mpr
    ⟨e,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).1,other (Finset.mem_inter.mp he).2⟩⟩
  have union : I.biUnion F = F i ∪ R := by
    calc
      I.biUnion F = (insert i (I.erase i)).biUnion F :=
        congrArg (fun z : Finset ι => z.biUnion F) (Finset.insert_erase hi).symm
      _ = _ := by simp only [R,Finset.biUnion_insert]
  have incl : R.card ≤ ∑ k ∈ I.erase i, (F k).card := Finset.card_biUnion_le
  have count := Finset.card_union_add_card_inter (F i) R
  have sum := Finset.sum_erase_add I (fun k => (F k).card) hi
  rw [union]
  omega

theorem one_credit {ι α : Type} [DecidableEq ι] [DecidableEq α]
    (U : Finset α) (J E : Finset ι) (F : ι → Finset α) (price : Nat)
    (ej : E ⊆ J) (covered : U ⊆ E.biUnion F) (slots : E.card ≤ price)
    (overhead : ∑ i ∈ E, ((F i).card-2) ≤ 1)
    {a b : ι} (ha : a ∈ J) (hb : b ∈ J) (ne : a ≠ b)
    (hit : (F a ∩ F b).Nonempty) :
    U.card ≤ J.card + price := by
  classical
  have basic : U.card ≤ (E.biUnion F).card := Finset.card_le_card covered
  have hsum : (∑ i ∈ E, (F i).card) ≤ 2*E.card+1 := by
    calc
      _ ≤ ∑ i ∈ E, (2+((F i).card-2)) := Finset.sum_le_sum fun i _ => by omega
      _ = 2*E.card+ ∑ i ∈ E, ((F i).card-2) := by simp [Finset.sum_add_distrib,Nat.mul_comm]
      _ ≤ _ := by omega
  have ecard := Finset.card_le_card ej
  by_cases eq : E = J
  · subst J
    have := overlap_loss E F ha hb ne hit
    omega
  · have strict := Finset.card_lt_card (lt_of_le_of_ne ej eq)
    have raw : (E.biUnion F).card ≤ ∑ i ∈ E, (F i).card := Finset.card_biUnion_le
    omega

end PEqualNP.Outside.L_meta_17647
