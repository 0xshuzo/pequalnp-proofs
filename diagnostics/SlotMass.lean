import Mathlib
namespace SlotMass
open Finset
open scoped BigOperators
variable {F : Type} [Fintype F] [DecidableEq F]

/-- Each copy of a duplicate flag either lies outside a slot or pays
the slot one of its 1+excess occurrences. -/
theorem count {k : ℕ} (e : F → ℕ) (hit : Fin k → F → Prop)
    [∀ t x, Decidable (hit t x)]
    (account : ∀ x, e x ≠ 0 → e x+1 = (univ.filter fun t => hit t x).card)
    (charge : ∀ t, 31 ≤ k+(univ.filter fun x => e x≠0 ∧ ¬hit t x).card)
    (positive : 0 < k) (budget : k ≤ 17) :
    (∑ x, e x)+238 ≤ 16*(univ.filter fun x => e x≠0).card := by
  classical
  let D := univ.filter fun x => e x≠0
  let inside (t : Fin k) := D.filter (hit t)
  have piece (t : Fin k) : (inside t).card + (univ.filter fun x => e x≠0 ∧ ¬hit t x).card = D.card := by
    have h := Finset.card_filter_add_card_filter_not (s := D) (p := hit t)
    simpa [inside,D,Finset.filter_filter] using h
  have bound (t : Fin k) : (inside t).card + 14 ≤ D.card := by
    have := charge t
    have := piece t
    omega
  have subamount : (∑ x ∈ D, e x) = ∑ x, e x := by
    apply Finset.sum_subset (Finset.subset_univ D)
    intro x _ hx
    by_contra h
    exact hx (Finset.mem_filter.mpr ⟨mem_univ _,h⟩)
  have total : ∑ t, (inside t).card = (∑ x, e x)+D.card := by
    simp only [inside, Finset.card_filter, Finset.sum_comm (s := (univ : Finset (Fin k))) (t := D)]
    rw [← subamount]
    have ha (x : F) (hx : x ∈ D) : (∑ t : Fin k, if hit t x then 1 else 0) = e x+1 := by
      have a := account x (Finset.mem_filter.mp hx).2
      simpa only [Finset.card_filter] using a.symm
    rw [Finset.sum_congr rfl ha, Finset.sum_add_distrib]
    simp
  have ht : 14 ≤ D.card := by
    have h := bound ⟨0,by omega⟩
    omega
  have sums : (∑ t, (inside t).card) ≤ k*(D.card-14) := by
    calc _ ≤ ∑ _ : Fin k, (D.card-14) :=
           Finset.sum_le_sum (fun t _ => by have h:=bound t; omega)
         _ = _ := by simp
  have lim := Nat.mul_le_mul_right (D.card-14) budget
  rw [total] at sums
  change (∑ x, e x)+238 ≤ 16*D.card
  omega
end SlotMass
