import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_25454.Simultaneous
open scoped BigOperators

/-- R are removed input wires, Z are constant live gate outputs and B are boundary
readers. No independence assumption is made on where the forward paths meet. -/
theorem charge (R Z B : Finset Nat) (inputs : Nat → Finset Nat)
    (rz : Disjoint R Z) (zb : Disjoint Z B)
    (reader : ∀ p∈R ∪ Z, ∃ j∈Z ∪ B, p∈inputs j)
    (arity : ∀ j∈Z, (inputs j).card≤2)
    (boundary : ∀ j∈B, ((inputs j)∩(R∪Z)).card≤1) :
    R.card ≤ Z.card + B.card := by
  classical
  let parent (p : Nat) : Nat := if hp : p∈R∪Z then (reader p hp).choose else 0
  have port (p : Nat) (hp : p∈R∪Z) : parent p∈Z∪B ∧ p∈inputs (parent p) := by
    simpa only [parent,dif_pos hp] using (reader p hp).choose_spec
  have sum := Finset.card_eq_sum_card_fiberwise (s:=R∪Z) (t:=Z∪B) (f:=parent) (fun p hp => (port p hp).1)
  let layer := fun j => (R∪Z).filter (fun p => parent p=j)
  have sub (j) : layer j ⊆ inputs j ∩ (R∪Z) := by
    intro p hp
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_inter.mpr ⟨e ▸ (port p h).2,h⟩
  have left : ∑ j∈Z,(layer j).card ≤ ∑ _j∈Z,2 :=
    Finset.sum_le_sum (fun j hj => (Finset.card_le_card ((sub j).trans Finset.inter_subset_left)).trans (arity j hj))
  have right : ∑ j∈B,(layer j).card ≤ ∑ _j∈B,1 :=
    Finset.sum_le_sum (fun j hj => (Finset.card_le_card (sub j)).trans (boundary j hj))
  change (R∪Z).card = ∑ j∈Z∪B,(layer j).card at sum
  rw [Finset.card_union_of_disjoint rz,Finset.sum_union zb] at sum
  simp at left right
  omega
end PEqualNP.Outside.L_meta_25454.Simultaneous
