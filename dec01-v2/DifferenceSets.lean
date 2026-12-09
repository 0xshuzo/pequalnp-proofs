import Mathlib

namespace MatchingRectangleFloor.DifferenceSets
open Finset

def errors {I : Type} [Fintype I] (v w : I → Bool) : Finset I :=
  univ.filter (fun i => v i ≠ w i)

/-- Encoding a word by its mismatches from any fixed center is injective. -/
theorem errors_inj {I : Type} [Fintype I] (v : I → Bool) : Function.Injective (errors v) := by
  intro a b eq
  funext i
  have same : (v i ≠ a i) ↔ (v i ≠ b i) := by
    have e : i∈errors v a ↔ i∈errors v b := by rw [eq]
    simpa [errors] using e
  cases h : v i <;> cases x : a i <;> cases y : b i <;> simp_all

/-- Finite ball counting as an injection into the union of the powerset layers. -/
theorem ball_size {I : Type} [Fintype I] [DecidableEq I]
    (s : Finset (I → Bool)) (v : I → Bool) (z : ℕ) :
    (s.filter (fun w => (errors v w).card ≤ z)).card ≤
      ∑ j ∈ range (z+1), (Fintype.card I).choose j := by
  classical
  let S := s.filter (fun w => (errors v w).card ≤ z)
  let U := (range (z+1)).biUnion (fun j => (univ : Finset I).powersetCard j)
  have sub : S.image (errors v) ⊆ U := by
    intro D h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    have sz : (errors v w).card≤z := (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (by omega : (errors v w).card<z+1),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have eq : (S.image (errors v)).card=S.card := card_image_of_injective S (errors_inj v)
  change S.card ≤ _
  calc
    _ = _ := eq.symm
    _ ≤ U.card := card_le_card sub
    _ ≤ ∑ j ∈ range (z+1), ((univ : Finset I).powersetCard j).card := card_biUnion_le
    _ = _ := by simp

/-- Central layer mass needed for turning full-cube tails into slice densities. -/
theorem central (l : ℕ) : 2^(2*l) ≤ (2*l+1)*(2*l).choose l := by
  rw [← Nat.sum_range_choose]
  calc
    _ ≤ ∑ _j ∈ range (2*l+1), (2*l).choose l := by
      apply sum_le_sum
      intro j _
      simpa only [show 2*l/2=l by omega] using Nat.choose_le_middle (2*l) j
    _ = _ := by simp

end MatchingRectangleFloor.DifferenceSets
