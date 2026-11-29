import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33659

open Finset

noncomputable section
open Classical

theorem all_ranks {α : Type} [Fintype α] (key : α → Nat) (hinj : Function.Injective key)
    {r : Nat} (hr : r < Fintype.card α) :
    ∃ a, (Finset.univ.filter fun b : α => key b < key a).card = r := by
  classical
  let below (a : α) := Finset.univ.filter fun b : α => key b < key a
  have lt (a : α) : (below a).card < Fintype.card α := by
    rw [← Finset.card_univ]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
    intro eq
    have h : a ∈ below a := eq.symm ▸ Finset.mem_univ a
    simpa [below] using h
  let rank (a : α) : Fin (Fintype.card α) := ⟨(below a).card, lt a⟩
  have strict {a b : α} (ab : key a < key b) : (rank a).val < (rank b).val := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro x hx
      simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.trans ab
    · intro eq
      have h : a ∈ below b := by simpa [below] using ab
      rw [← eq] at h
      simpa [below] using h
  have inj : Function.Injective rank := by
    intro a b eq
    apply hinj
    rcases lt_trichotomy (key a) (key b) with h | h | h
    · have k := strict h
      rw [eq] at k
      exact (Nat.lt_irrefl _ k).elim
    · exact h
    · have k := strict h
      rw [eq] at k
      exact (Nat.lt_irrefl _ k).elim
  have all : Finset.univ.image rank = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [Finset.card_image_of_injective _ inj]
  have mem : (⟨r,hr⟩ : Fin (Fintype.card α)) ∈ Finset.univ.image rank := by simp [all]
  obtain ⟨a, _, hit⟩ := Finset.mem_image.mp mem
  exact ⟨a, congrArg Fin.val hit⟩

theorem member_rank {α : Type} [Finite α] (member : α → Prop) (key : α → Nat)
    (inj : ∀ a b, member a → member b → key a = key b → a = b)
    {r : Nat} (valid : r < Nat.card {a // member a}) :
    ∃ a, member a ∧ Nat.card {b // member b ∧ key b < key a} = r := by
  classical
  let A := {a // member a}
  letI := Fintype.ofFinite A
  let K (a : A) := key a.1
  have hi : Function.Injective K := fun a b eq => Subtype.ext (inj a.1 b.1 a.2 b.2 eq)
  have h : r < Fintype.card A := by simpa [A, Nat.card_eq_fintype_card] using valid
  obtain ⟨a,rank⟩ := all_ranks K hi h
  let T := Finset.univ.filter fun b : A => K b < K a
  let e : {b // member b ∧ key b < key a.1} ≃ ↥T :=
    { toFun := fun b => ⟨⟨b.1,b.2.1⟩, by simpa [T,K] using b.2.2⟩
      invFun := fun b => ⟨b.1.1,b.1.2,(Finset.mem_filter.mp b.2).2⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  refine ⟨a.1, a.2, (Nat.card_congr e).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact rank

end
end PEqualNP.Outside.L_meta_33659
