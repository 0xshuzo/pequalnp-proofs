import Mathlib

namespace MatchingPerimeter
open Finset
open scoped BigOperators

/-- A rectangle meeting every other rectangle in exactly one row has a
    computable incidence sum over the rows of that rectangle. -/
theorem universalSum {k : Nat} (i : Fin k) (meet width : Fin k → Nat)
    (one : ∀ j, j ≠ i → meet j = 1) :
    (∑ j, meet j * width j) + width i =
      meet i * width i + ∑ j, width j := by
  have x := Finset.sum_erase_add (Finset.univ : Finset (Fin k))
    (fun j => meet j * width j) (Finset.mem_univ i)
  have y := Finset.sum_erase_add (Finset.univ : Finset (Fin k)) width (Finset.mem_univ i)
  have same : (∑ j ∈ (Finset.univ : Finset (Fin k)).erase i, meet j * width j) =
      ∑ j ∈ (Finset.univ : Finset (Fin k)).erase i, width j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [one j (Finset.ne_of_mem_erase hj)]
  rw [same] at x
  omega

/-- The input lower bounds are the two physical row/column sums for the chosen
    rectangle; the upper bound permits three extra units of perimeter among
    the sixteen other slots. -/
theorem noPerimeter (a b perimeterRows perimeterCols : Nat)
    (a6 : 6 ≤ a) (b6 : 6 ≤ b) (area : a*b ≤ 60)
    (rows : 25*a+16+b ≤ a*b+perimeterCols)
    (cols : 25*b+16+a ≤ a*b+perimeterRows)
    (total : perimeterRows+perimeterCols ≤ a+b+259) : False := by
  have u := Nat.mul_le_mul_left a b6
  have v := Nat.mul_le_mul_right b a6
  have a10 : a ≤ 10 := by omega
  have b10 : b ≤ 10 := by omega
  interval_cases a <;> interval_cases b <;> omega
end MatchingPerimeter
