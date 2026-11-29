import PEqualNP.Defs

namespace ClampRefund9743
open Finset
open scoped BigOperators

def inputFee (k : Nat) (dead : Nat → Bool) := (range k).filter (fun i => dead i = true)
def gateFee {g : Nat} (a b : Fin g → Nat) (dead : Nat → Bool) :=
  univ.filter (fun j => dead (a j) = true ∨ dead (b j) = true)
theorem refund {k g : Nat} (a b : Fin g → Nat) (dead : Nat → Bool)
    (reads : ∀ i < k+g, dead i = true → ∃ j, a j = i ∨ b j = i)
    (join : ∀ j, dead (a j) = true → dead (b j) = true → dead (k+j.val) = true) :
    (inputFee k dead).card ≤ (gateFee a b dead).card := by
  classical
  let raw := inputFee k dead
  let site := (univ : Finset (Fin g)).filter (fun j => dead (k+j.val) = true)
  let box := site.image (fun j => k+j.val)
  let inPorts (j : Fin g) := ({a j,b j} : Finset Nat).filter (fun w => dead w = true)
  have separate : Disjoint raw box := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have u := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp hx'
    omega
  have cover : raw ∪ box ⊆ univ.biUnion inPorts := by
    intro x hx
    obtain hr|hb := mem_union.mp hx
    · have ⟨r,d⟩ := mem_filter.mp hr
      have lt := mem_range.mp r
      obtain ⟨j,hj⟩ := reads x (by omega) d
      exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨by rcases hj with eq|eq <;> simp [eq],d⟩⟩
    · obtain ⟨j,inSite,rfl⟩ := mem_image.mp hb
      have d := (mem_filter.mp inSite).2
      obtain ⟨t,ht⟩ := reads (k+j.val) (by omega) d
      exact mem_biUnion.mpr ⟨t,mem_univ _,mem_filter.mpr ⟨by rcases ht with eq|eq <;> simp [eq],d⟩⟩
  have localBound (j : Fin g) :
      (inPorts j).card ≤ (if dead (a j) = true ∨ dead (b j) = true then 1 else 0)
                          + (if dead (k+j.val) = true then 1 else 0) := by
    cases ha : dead (a j) <;> cases hb : dead (b j)
    · by_cases eq : a j = b j <;> simp [inPorts,eq,ha,hb]
    · by_cases eq : a j = b j <;> simp_all [inPorts]
    · by_cases eq : a j = b j <;> simp_all [inPorts]
    · have hc := join j ha hb
      by_cases eq : a j = b j <;> simp [inPorts,ha,hb,hc,eq]
  have bill := ((card_le_card cover).trans (Finset.card_biUnion_le)).trans
    (Finset.sum_le_sum (s := univ) fun j _ => localBound j)
  have inj : Function.Injective (fun j : Fin g => k+j.val) := fun i j eq => Fin.ext (by omega)
  rw [Finset.card_union_of_disjoint separate] at bill
  have reindex : box.card = site.card := Finset.card_image_of_injective site inj
  rw [reindex,Finset.sum_add_distrib,←Finset.card_filter,←Finset.card_filter] at bill
  exact Nat.le_of_add_le_add_right bill
end ClampRefund9743
