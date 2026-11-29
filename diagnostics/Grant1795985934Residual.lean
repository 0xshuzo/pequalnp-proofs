import PEqualNP.Defs

namespace TripleThreshold10007
open Finset
open scoped BigOperators

variable {A : Type} [DecidableEq A]

def price (w : A → Nat) (s : Finset A) := ∑ x ∈ s, w x

theorem union_price (w : A → Nat) (s t : Finset A) :
    price w (s ∪ t) ≤ price w s + price w t := by
  classical
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := w)
  unfold price
  omega

theorem bound {I : Type} [DecidableEq I] (xs : Finset I)
    (F : I → Finset A) (w : A → Nat) (s : Finset A)
    (cover : ∀ a∈s, ∃ i∈xs, a∈F i) :
    price w s ≤ ∑ i∈xs,price w (F i) := by
  classical
  have aux (q : Finset I) : price w (q.biUnion F) ≤ ∑ i∈q,price w (F i) := by
    induction q using Finset.induction_on with
    | empty => simp [price]
    | @insert i t hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      exact (union_price w _ _).trans (Nat.add_le_add_left ih _)
  have sub : s ⊆ xs.biUnion F := by
    intro a ha
    exact Finset.mem_biUnion.mpr (cover a ha)
  have h : price w s ≤ price w (xs.biUnion F) :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  exact h.trans (aux xs)

/-- Once a covering slot is chosen, every other slot must earn enough weight on its residual. -/
theorem root_filter (s : Finset A) (F : Fin 11 → Finset A) (w : A → Nat)
    (cover : ∀ a∈s, ∃ i,a∈F i) (cap : ∀ i,price w (F i) ≤ 19184)
    (total : price w s = 209088) :
    ∃ r, 19008 ≤ price w (F r) ∧
      ∀ j, j≠r → 209088 ≤ price w (F r) + price w (F j \ F r) + 9*19184 := by
  classical
  have first := bound Finset.univ F w s (fun a h => by simpa using cover a h)
  obtain ⟨r,hr⟩ : ∃ r,19008 ≤ price w (F r) := by
    by_contra! small
    have z : (∑ i,price w (F i)) ≤ ∑ _i : Fin 11, 19007 :=
      Finset.sum_le_sum (fun i _ => by have := small i; omega)
    simp at z
    omega
  refine ⟨r,hr,?_⟩
  intro j diff
  let others : Finset (Fin 11) := (Finset.univ.erase r).erase j
  have jc : j∈Finset.univ.erase r := Finset.mem_erase.mpr ⟨diff,Finset.mem_univ _⟩
  have num : others.card=9 := by
    dsimp [others]
    rw [Finset.card_erase_of_mem jc, Finset.card_erase_of_mem (Finset.mem_univ r)]
    decide
  let rest := s \ (F r ∪ F j)
  have cv : ∀ a∈rest,∃ i∈others,a∈F i := by
    intro a ha
    obtain ⟨hs,no⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨i,hi⟩ := cover a hs
    have nr : i≠r := fun e => no (Finset.mem_union_left _ (e ▸ hi))
    have nj : i≠j := fun e => no (Finset.mem_union_right _ (e ▸ hi))
    exact ⟨i,Finset.mem_erase.mpr ⟨nj,Finset.mem_erase.mpr ⟨nr,Finset.mem_univ _⟩⟩,hi⟩
  have rz := bound others F w rest cv
  have cz : (∑ i∈others,price w (F i)) ≤ ∑ _i∈others,19184 :=
    Finset.sum_le_sum (fun i _ => cap i)
  simp [num] at cz
  have sub : s ⊆ F r ∪ (F j \ F r) ∪ rest := by
    intro a ha
    by_cases ar : a∈F r
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ar)
    · by_cases aj : a∈F j
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨aj,ar⟩))
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha,fun e => (Finset.mem_union.mp e).elim ar aj⟩)
  have mon : price w s ≤ price w (F r ∪ (F j \ F r) ∪ rest) :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  have p := union_price w (F r) (F j \ F r)
  have q := union_price w (F r ∪ (F j \ F r)) rest
  omega

end TripleThreshold10007
