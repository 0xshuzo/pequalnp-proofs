import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10008.OwnerWidth
variable {α β κ : Type} [Fintype α] [Fintype κ] [DecidableEq α] [DecidableEq β] [DecidableEq κ]
open scoped BigOperators
abbrev Box (α β : Type) := Finset α × Finset β
def touches (R : κ → Box α β) (p : α) : Finset κ := Finset.univ.filter fun k => p ∈ (R k).1
def owners (R : κ → Box α β) (p : α) (j : β) : Finset κ :=
  (touches R p).filter fun k => j ∈ (R k).2
def load (R : κ → Box α β) (p : α) : ℕ := ∑ k ∈ touches R p, (R k).2.card

theorem charge (R : κ → Box α β) (m : α → ℕ)
    (peak : ∀ p : α, ∃ j : β, m p ≤ (owners R p j).card) (b : ℕ) :
    (∑ p : α, (b*m p - load R p)) ≤ ∑ k : κ, (R k).1.card * (b - (R k).2.card) := by
  classical
  have one (p : α) : b*m p - load R p ≤ ∑ k ∈ touches R p, (b-(R k).2.card) := by
    obtain ⟨j,hj⟩ := peak p
    have le : m p ≤ (touches R p).card :=
      hj.trans (Finset.card_le_card (Finset.filter_subset _ _))
    apply Nat.sub_le_iff_le_add.mpr
    unfold load
    rw [← Finset.sum_add_distrib]
    calc
      b*m p ≤ b*(touches R p).card := Nat.mul_le_mul_left _ le
      _ = ∑ _k ∈ touches R p, b := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun k _ => by omega)
  calc
    _ ≤ ∑ p : α, ∑ k ∈ touches R p,(b-(R k).2.card) := Finset.sum_le_sum (fun p _ => one p)
    _ = _ := by
      simp only [touches,Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      simp [Finset.sum_ite, Nat.mul_comm]

theorem mod_two_le_sum {ι : Type} (s : Finset ι) (f : ι → ℕ) :
    (∑ k ∈ s,f k) % 2 ≤ ∑ k ∈ s, f k % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Nat.add_mod]
    exact (Nat.mod_le _ _).trans (Nat.add_le_add_left ih _)

theorem odd_load_budget (R : κ → Box α β) :
    ∑ p : α, (load R p % 2) ≤ ∑ k : κ,(R k).1.card * ((R k).2.card % 2) := by
  classical
  calc
    _ ≤ ∑ p : α, ∑ k ∈ touches R p, ((R k).2.card % 2) :=
      Finset.sum_le_sum (fun p _ => mod_two_le_sum (touches R p) _)
    _ = _ := by
      simp only [touches,Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      simp [Finset.sum_ite,Nat.mul_comm]
end PEqualNP.Outside.L_meta_10008.OwnerWidth
