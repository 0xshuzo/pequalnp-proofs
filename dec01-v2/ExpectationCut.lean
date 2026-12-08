import Mathlib

namespace AndreevFloor

/-- A lower cost on every block-hitting restriction times its probability bounds the expectation. -/
theorem conditional_price {R : Type*} (all hit : Finset R) (sub : hit ⊆ all)
    (prob price : R → ℝ) (hard : ℝ)
    (hp : ∀ r ∈ all, 0 ≤ prob r) (hc : ∀ r ∈ all, 0 ≤ price r)
    (lower : ∀ r ∈ hit, hard ≤ price r) :
    (∑ r ∈ hit, prob r) * hard ≤ ∑ r ∈ all, prob r * price r := by
  calc
    _ = ∑ r ∈ hit, prob r * hard := by rw [Finset.sum_mul]
    _ ≤ ∑ r ∈ hit, prob r * price r := by
      exact Finset.sum_le_sum (fun r hr => mul_le_mul_of_nonneg_left (lower r hr) (hp r (sub hr)))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun r hr _ => mul_nonneg (hp r hr) (hc r hr))

theorem quadratic_price {x a : ℝ} (hx : 0 ≤ x) (large : 2 ≤ a) (shrink : a ≤ x^2+x) :
    a ≤ 2*x^2 := by
  have one : 1 ≤ x := by
    by_contra! h
    nlinarith [mul_nonneg hx (sub_nonneg.mpr h.le)]
  nlinarith [mul_nonneg hx (sub_nonneg.mpr one)]

end AndreevFloor
