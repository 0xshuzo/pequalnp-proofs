import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10008.RootedGreedy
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


abbrev V := Fin 31
abbrev Cell := V × V
abbrev Box := Finset V × Finset V

def matrix (i j : V) : Bool := (([1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210, 134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584, 6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504, 1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868, 570949736] : List Nat).getD i.val 0).testBit j.val

def arms : Finset Cell := univ.filter fun z =>
  matrix z.1 z.2 = false ∧
  ((matrix z.1 0 = true ∧ matrix 0 z.2 = false ∧ z.2 ≠ 0) ∨
   (matrix 0 z.2 = true ∧ matrix z.1 0 = false ∧ z.1 ≠ 0))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem arm_count : arms.card = 240 := by decide +kernel

def coversCell (R : Box) (x : Cell) : Prop := x.1 ∈ R.1 ∧ x.2 ∈ R.2
instance (R : Box) (x : Cell) : Decidable (coversCell R x) := by unfold coversCell; infer_instance

def footprint (R : Box) := arms.filter (coversCell R)

theorem owner_misses {R : Box} (plain : ∀ i∈R.1, ∀ j∈R.2, matrix i j = false)
    (center : coversCell R (0,0)) : footprint R = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨arm,hit⟩ := Finset.mem_filter.mp hz
  rcases (Finset.mem_filter.mp arm).2.2 with h | h
  · have eq := plain z.1 hit.1 0 center.2
    exact Bool.false_ne_true (eq.symm.trans h.1)
  · have eq := plain 0 center.1 z.2 hit.2
    exact Bool.false_ne_true (eq.symm.trans h.1)

theorem card_bound {I A : Type} [DecidableEq I] [DecidableEq A] (S : Finset I)
    (F : I → Finset A) (q : Finset A) (h : ∀ x∈q, ∃ t∈S, x∈F t) :
    q.card ≤ ∑ t∈S, (F t).card := by
  simpa [price] using bound S F (fun _ => 1) q h

theorem physical_two_maxima (owned : Fin 9 → Box) (other : Fin 8 → Box)
    (plain : ∀ t, ∀ i∈(owned t).1, ∀ j∈(owned t).2, matrix i j = false)
    (center : ∀ t, coversCell (owned t) (0,0))
    (cover : ∀ x : Cell, matrix x.1 x.2 = false →
      (∃ t, coversCell (owned t) x) ∨ (∃ t, coversCell (other t) x)) :
    ∃ r s : Fin 8, s ≠ r ∧ 30 ≤ (footprint (other r)).card ∧
      240 ≤ (footprint (other r)).card + 7 * ((footprint (other s)) \ (footprint (other r))).card ∧
      (∀ j, (footprint (other j)).card ≤ (footprint (other r)).card) ∧
      (∀ j, j ≠ r → ((footprint (other j)) \ (footprint (other r))).card ≤
        ((footprint (other s)) \ (footprint (other r))).card) := by
  classical
  let F (t : Fin 8) := footprint (other t)
  have hc : ∀ x∈arms, ∃ t, x∈F t := by
    intro x hx
    rcases cover x (Finset.mem_filter.mp hx).2.1 with h | h
    · obtain ⟨t,ht⟩ := h
      have bad : x∈footprint (owned t) := Finset.mem_filter.mpr ⟨hx,ht⟩
      rw [owner_misses (plain t) (center t)] at bad
      exact False.elim ((Finset.notMem_empty _) bad)
    · obtain ⟨t,ht⟩ := h
      exact ⟨t,Finset.mem_filter.mpr ⟨hx,ht⟩⟩
  obtain ⟨r,_,hr⟩ := Finset.exists_max_image (univ : Finset (Fin 8)) (fun t => (F t).card)
    (Finset.univ_nonempty)
  have bd := card_bound univ F arms (fun x hx => by simpa using hc x hx)
  have up := Finset.sum_le_sum (s:=(univ : Finset (Fin 8))) (fun j hj => hr j hj)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at up
  rw [arm_count] at bd
  let rest : Finset (Fin 8) := univ.erase r
  have nr : rest.card = 7 := by
    dsimp [rest]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    decide
  have ne : rest.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s,hs,hm⟩ := Finset.exists_max_image rest (fun j => (F j \ F r).card) ne
  have cov : ∀ x∈arms \ F r, ∃ t∈rest, x∈F t \ F r := by
    intro x hx
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨t,ht⟩ := hc x hx
    refine ⟨t,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,Finset.mem_sdiff.mpr ⟨ht,hn⟩⟩
    rintro rfl
    exact hn ht
  have rb := card_bound rest (fun j => F j \ F r) (arms \ F r) cov
  have ru := Finset.sum_le_sum (s:=rest) (fun j hj => hm j hj)
  simp only [Finset.sum_const,nr,nsmul_eq_mul] at ru
  have sub : F r ⊆ arms := Finset.filter_subset _ _
  have divideArms := Finset.card_sdiff_add_card_eq_card sub
  rw [arm_count] at divideArms
  refine ⟨r,s,(Finset.mem_erase.mp hs).1,?_,?_,fun j => hr j (Finset.mem_univ j),?_⟩
  · change 30 ≤ (F r).card
    omega
  · change 240 ≤ (F r).card + 7*(F s \ F r).card
    omega
  · intro j hj
    exact hm j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)

theorem necessary_fee (d fixedCount freeCount fixedFee freeFee own : Nat)
    (available : d ≤ fixedCount*fixedFee + freeCount*freeFee + own) :
    d - (fixedCount*fixedFee + freeCount*freeFee) ≤ own := by omega

end PEqualNP.Outside.L_meta_10008.RootedGreedy
