import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10025.AffinePrice

open scoped BigOperators
open Finset

theorem square_reindex {V : Type} [Fintype V] (S : Finset V) (h : V → V → ℤ) :
    (∑ x ∈ S, ∑ y ∈ S, ∑ z, h x z * h y z) = ∑ z, (∑ x ∈ S, h x z)^2 := by
  calc
    _ = ∑ x ∈ S, ∑ z, ∑ y ∈ S, h x z * h y z := by
      apply sum_congr rfl
      intro x _
      exact sum_comm
    _ = ∑ z, ∑ x ∈ S, ∑ y ∈ S, h x z * h y z := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro z _
      rw [pow_two, sum_mul]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]


theorem diagonalSum {V : Type} [Fintype V] [DecidableEq V] (E : V → V → ℤ)
    (price : ∀ x, (∑ y ∈ univ.erase x, |E x y|) ≤ E x x) (S : Finset V) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S, E x y := by
  apply sum_nonneg
  intro x hx
  have sub : S.erase x ⊆ univ.erase x := erase_subset_erase _ (subset_univ S)
  have part := sum_le_sum_of_subset_of_nonneg sub
    (f := fun y => |E x y|) (fun y _ _ => abs_nonneg (E x y))
  have low := sum_le_sum (s := S.erase x) (fun y _ => neg_abs_le (E x y))
  rw [sum_neg_distrib] at low
  have total := sum_erase_add (s := S) (fun y => E x y) hx
  have point := price x
  omega

theorem integerGram {V : Type} [Fintype V] [DecidableEq V] (S : Finset V)
    (T E Q : V → V → ℤ)
    (eqn : ∀ x y, T x y = (∑ z,Q x z * Q y z) + E x y)
    (price : ∀ x, (∑ y ∈ univ.erase x, |E x y|) ≤ E x x) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S,T x y := by
  simp_rw [eqn]
  simp only [sum_add_distrib,square_reindex]
  exact add_nonneg (sum_nonneg fun z _ => sq_nonneg _) (diagonalSum E price S)

theorem privateTriangles (b e t : ℤ) (bound : b ≤ 205)
    (gram : 949*b^2 ≤ 40000*e + 170000*b)
    (tri : 6000 - 30*b + 2*e ≤ 3*t) : 34 ≤ t := by
  by_contra! bad
  have room : t ≤ 33 := by omega
  nlinarith [sq_nonneg (b-205)]

theorem twoAtPoint (b e t : ℤ) (bound : b ≤ 189)
    (gram : 949*b^2 ≤ 40000*e + 170000*b)
    (tri : 6000 - 30*b + 2*e ≤ 3*t) : 600-b < 3*t := by
  nlinarith [sq_nonneg (b-189)]

def columnSquareCap (b : ℤ) : ℤ :=
  ([2379, 2323, 2265, 2206, 2146, 2087, 2027, 1967, 1908, 1848, 1787, 1725, 1663, 1601, 1539] : List ℤ).getD (b-187).toNat 0

theorem repeatedCenters (b e t q : ℤ) (bound : b ≤ 201)
    (baseGram : 949*b^2 ≤ 40000*e + 170000*b)
    (columnGram : 1039*b^2 ≤ 40000*e + 124000*b + 5000*q)
    (columns : 187 ≤ b → q ≤ columnSquareCap b)
    (tri : 6000 - 30*b + 2*e ≤ 3*t) :
    146 ≤ t ∧ 635-b ≤ 3*t := by
  by_cases low : b ≤ 186
  · constructor <;> nlinarith [sq_nonneg (b-186)]
  have start : 187 ≤ b := by omega
  have sq := columns start
  clear columns baseGram low
  interval_cases b <;> norm_num [columnSquareCap] at sq columnGram tri ⊢ <;> omega
end PEqualNP.Outside.L_meta_10025.AffinePrice
