import Mathlib
import PEqualNP.Defs
namespace EmptyLeaf33669
open Finset

theorem deg_one_sum {E : Type} [DecidableEq E] (S : Finset E) (coef : Finset E → Int) :
    (S.powerset.filter (fun T => T.card ≤ 1)).sum coef =
      coef ∅ + S.sum (fun e => coef {e}) := by
  classical
  have shape : S.powerset.filter (fun T => T.card ≤ 1) =
      insert ∅ (S.image (fun e => ({e}:Finset E))) := by
    ext T
    simp only [mem_filter,mem_powerset,mem_insert,mem_image]
    constructor
    · rintro ⟨sub,small⟩
      rcases T.eq_empty_or_nonempty with eq | ⟨e,he⟩
      · exact Or.inl eq
      · exact Or.inr ⟨e,sub he,eq_of_subset_of_card_le (singleton_subset_iff.mpr he) (by simpa using small)⟩
    · rintro (rfl|⟨e,he,rfl⟩)
      · simp
      · exact ⟨singleton_subset_iff.mpr he,by simp⟩
  rw [shape,sum_insert (by simp),sum_image]
  intro a _ b _ h
  simpa using h

theorem deg_one_iff {E F : Type} [DecidableEq E] (score : F → Nat)
    (probe : F → Finset E) (fits : F → Prop) :
    (∃ coef : Finset E → Int, ∀ f, fits f → (score f : Int) =
       ((probe f).powerset.filter (fun T => T.card≤1)).sum coef) ↔
    ∃ b : Int, ∃ w : E → Int, ∀ f, fits f → (score f : Int)=b+(probe f).sum w := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a ∅,fun e => a {e},fun f hf => (h f hf).trans (deg_one_sum _ _)⟩
  · rintro ⟨b,w,h⟩
    refine ⟨fun T => if T=∅ then b else T.sum w,?_⟩
    intro f hf
    rw [deg_one_sum,h f hf]
    simp
end EmptyLeaf33669
