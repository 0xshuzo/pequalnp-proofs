import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_5060.Reads
variable {P I : Type*} [Fintype P] [Fintype I] [DecidableEq P] [DecidableEq I]
def tags (R : P → Finset I) (i : I) := Finset.univ.filter fun p => i∈R p
def three (R : P → Finset I) := Finset.univ.filter fun p => (R p).card=3
theorem total (R : P → Finset I) : (∑ i : I,(tags R i).card) = ∑ p : P, (R p).card := by
  classical
  calc
    _ = ∑ i : I, ∑ p : P, if i∈R p then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp [tags,Finset.card_filter]
    _ = ∑ p : P, ∑ i : I, if i∈R p then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      simp
theorem bound (R : P → Finset I) (cap : ∀ p : P,(R p).card≤3) :
    (∑ i : I,(tags R i).card) ≤ 2*Fintype.card P+(three R).card := by
  classical
  have item (p : P) : (R p).card ≤ 2+(if (R p).card=3 then 1 else 0) := by
    have := cap p
    split <;> omega
  have le:=Finset.sum_le_sum (s:=Finset.univ) (fun p _=>item p)
  rw [total]
  simpa [three,Finset.sum_add_distrib,Finset.card_filter,Nat.mul_comm] using le
end PEqualNP.Outside.L_meta_5060.Reads
