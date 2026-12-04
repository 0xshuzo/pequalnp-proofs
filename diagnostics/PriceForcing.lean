import Mathlib
namespace PEqualNP.Outside.L_lib_3410_aux
open scoped BigOperators

theorem forcedPrice {E : Type*} [DecidableEq E] (S on : Finset E) (w : E → ℕ)
    (k B : ℕ) (bound : S.sum w < B) :
    k+B*on.card ≤ S.sum (fun e => w e + if e∈on then B else 0) ↔
      on ⊆ S ∧ k ≤ S.sum w := by
  classical
  have count : (∑ e ∈ S, if e∈on then B else 0) = B*(S∩on).card := by
    rw [← Finset.sum_filter]
    have eq : S.filter (fun e => e∈on) = S∩on := by ext; simp
    rw [eq,Finset.sum_const,nsmul_eq_mul,Nat.mul_comm]
  rw [Finset.sum_add_distrib,count]
  constructor
  · intro price
    by_cases sub : on ⊆ S
    · have eq : S∩on=on := Finset.inter_eq_right.mpr sub
      rw [eq] at price
      exact ⟨sub,by omega⟩
    · have small : (S∩on).card < on.card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,?_⟩
        intro eq
        have inc : S∩on ⊆ S := Finset.inter_subset_left
        rw [eq] at inc
        exact sub inc
      have quota := Nat.mul_le_mul_left B (show (S∩on).card+1 ≤ on.card by omega)
      rw [Nat.mul_add,Nat.mul_one] at quota
      omega
  · rintro ⟨sub,price⟩
    have eq : S∩on=on := Finset.inter_eq_right.mpr sub
    rw [eq]
    omega

theorem sameBoardQuery {E : Type*} [DecidableEq E] (legal : Finset E → Prop)
    (w : E → ℕ) (k B : ℕ) (on off : Finset E) (bound : ∀ S, legal S → S.sum w < B) :
    (∃ S, legal S ∧ on ⊆ S ∧ Disjoint S off ∧ k ≤ S.sum w) ↔
      ∃ S, (legal S ∧ Disjoint S off) ∧ k+B*on.card ≤ S.sum (fun e => w e + if e∈on then B else 0) := by
  constructor
  · rintro ⟨S,good,inc,dis,price⟩
    exact ⟨S,⟨good,dis⟩,(forcedPrice S on w k B (bound _ good)).mpr ⟨inc,price⟩⟩
  · rintro ⟨S,⟨good,dis⟩,price⟩
    obtain ⟨inc,ok⟩ := (forcedPrice S on w k B (bound _ good)).mp price
    exact ⟨S,good,inc,dis,ok⟩
end PEqualNP.Outside.L_lib_3410_aux
