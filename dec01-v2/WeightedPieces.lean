import Mathlib

/-! Public finite-sum certificates for square-root budgets of a tree partition. -/

namespace WeightedPieces

open scoped BigOperators

private lemma full_charge {r w : ℝ} (hr : 0 ≤ r) (hw : r ≤ w) :
    Real.sqrt r * Real.sqrt w ≤ w := by
  have hs := Real.sqrt_le_sqrt hw
  calc
    _ ≤ Real.sqrt w * Real.sqrt w :=
      mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = w := by rw [← sq, Real.sq_sqrt (le_trans hr hw)]

private lemma short_charge {r w : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w) :
    2 * Real.sqrt r * Real.sqrt w ≤ r/2 + 2*w := by
  have h := sq_nonneg (Real.sqrt r - 2 * Real.sqrt w)
  nlinarith only [h, Real.sq_sqrt hr, Real.sq_sqrt hw]

/-- A terminal uses one square-root charge, a full chain uses two, and every
remaining chain uses two. Controlling the number of remainders by the total
terminal weight gives coefficient two, independent of all three counts. -/
theorem weighted_squares {α β γ : Type*} (term : Finset α) (full : Finset β)
    (remn : Finset γ) (t : α → ℝ) (w : β → ℝ) (u : γ → ℝ) (r : ℝ)
    (hr : 0 ≤ r) (ht : ∀ i ∈ term, r ≤ t i) (hw : ∀ i ∈ full, r ≤ w i)
    (hu : ∀ i ∈ remn, 0 ≤ u i)
    (hcount : remn.card * r ≤ 2 * ∑ i ∈ term, t i) :
    Real.sqrt r * ((∑ i ∈ term, Real.sqrt (t i)) +
      2 * (∑ i ∈ full, Real.sqrt (w i)) + 2 * ∑ i ∈ remn, Real.sqrt (u i)) ≤
      2 * ((∑ i ∈ term, t i) + (∑ i ∈ full, w i) + ∑ i ∈ remn, u i) := by
  have sum_full {δ : Type*} (s : Finset δ) (v : δ → ℝ) (hv : ∀ i ∈ s, r ≤ v i) :
      Real.sqrt r * (∑ i ∈ s, Real.sqrt (v i)) ≤ ∑ i ∈ s, v i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => full_charge hr (hv i hi))
  have sum_short : (2 * Real.sqrt r) * (∑ i ∈ remn, Real.sqrt (u i)) ≤
      remn.card * (r/2) + 2*∑ i ∈ remn, u i := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ remn, (r/2 + 2*u i) :=
        Finset.sum_le_sum (fun i hi => short_charge hr (hu i hi))
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]
  nlinarith only [sum_full term t ht, sum_full full w hw, sum_short, hcount]

/-- Convex growth can be paid from concave slack by checking just the endpoints.
Here the two chord inequalities are hypotheses, so no differentiability or
integrability of the particular growth function is required. -/
theorem pay_chord {r s : ℝ → ℝ} {y : ℝ} (hl : 1 ≤ y) (hu : y ≤ 2)
    (hr : r y ≤ (2-y)*r 1 + (y-1)*r 2)
    (hs : (2-y)*s 1 + (y-1)*s 2 ≤ s y)
    (h1 : r 1 ≤ s 1) (h2 : r 2 ≤ s 2) : r y ≤ s y := by
  apply hr.trans
  apply le_trans _ hs
  gcongr

end WeightedPieces
