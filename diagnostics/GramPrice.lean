import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10008.GramPrice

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
    _ = _ := by simp only [pow_two, sum_mul, mul_sum]

theorem gram_nonneg {V : Type} [Fintype V] (S : Finset V) (h r : V → V → ℤ) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S, ∑ z, (h x z * h y z + r x z * r y z) := by
  simp only [sum_add_distrib, square_reindex]
  exact add_nonneg (sum_nonneg fun i _ => sq_nonneg _) (sum_nonneg fun i _ => sq_nonneg _)

theorem three_petals (b e t : ℤ) (hb : b ≤ 244)
    (tri : 11625 + 2*e ≤ 3*t + 45*b)
    (gram : 33*b^2 ≤ 155*(8*e+45*b)) : 2*(775-b) < 3*t := by
  nlinarith [sq_nonneg (b-244)]

theorem four_petals (b e t : ℤ) (hb : b ≤ 225)
    (tri : 11625 + 2*e ≤ 3*t + 45*b)
    (gram : 33*b^2 ≤ 155*(8*e+45*b)) : 3*(775-b) < 3*t := by
  nlinarith [sq_nonneg (b-225)]

theorem five_petals (b e t : ℤ) (hb : b ≤ 206)
    (tri : 11625 + 2*e ≤ 3*t + 45*b)
    (gram : 33*b^2 ≤ 155*(8*e+45*b)) : 4*(775-b) < 3*t := by
  nlinarith [sq_nonneg (b-206)]

theorem pointed {V : Type} (S : Finset V) (load : V → ℕ) (a : ℕ)
    (h : a * S.card < ∑ x ∈ S, load x) : ∃ x ∈ S, a < load x := by
  classical
  by_contra! small
  have le := sum_le_sum (s := S) (fun x hx => small x hx)
  simp only [sum_const, nsmul_eq_mul] at le
  rw [Nat.mul_comm] at h
  exact (not_lt_of_ge le h)

end PEqualNP.Outside.L_meta_10008.GramPrice
