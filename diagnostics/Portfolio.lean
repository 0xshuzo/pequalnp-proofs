import PEqualNP.Outside.L_meta_10006

namespace Portfolio10007
open PEqualNP.Outside.L_meta_10006 Finset
open scoped BigOperators

noncomputable def fee {k : Nat} (R : Fin k → Box) (i : V) : ℝ :=
  ∑ t, if i ∈ (R t).1 then (1:ℝ) / (R t).1.card else 0

theorem feeBound {k : Nat} (R : Fin k → Box) : ∑ i, fee R i ≤ (k:ℝ) := by
  classical
  unfold fee
  rw [sum_comm]
  calc
    _ ≤ ∑ _t : Fin k, (1:ℝ) := by
      apply sum_le_sum
      intro t _
      rw [← sum_filter]
      have same : univ.filter (fun i => i ∈ (R t).1) = (R t).1 := by ext x; simp
      rw [same]
      by_cases h : (R t).1.card = 0
      · simp [h]
      · have nz : ((R t).1.card : ℝ) ≠ 0 := by exact_mod_cast h
        simp [nsmul_eq_mul,nz]
    _ = _ := by simp

noncomputable def transform (f : V → ℝ) : E :=
  ∑ j, f j • signedRow (fun a b : V => code b a) j

noncomputable def colIndicator (B : Box) (j : V) : ℝ := if j ∈ B.2 then 1 else 0

noncomputable def signal {k : Nat} (R : Fin k → Box) (i : V) (w : Fin k → ℝ) : E :=
  ∑ t, (if i ∈ (R t).1 then w t else 0) • transform (colIndicator (R t))

theorem projectedBudget {k : Nat} (R : Fin k → Box) (w : V → Fin k → ℝ) (h : V → ℝ)
    (pos : ∀ i, 0 < ‖signal R i (w i)‖ ^ 2)
    (cert : ∀ i, h i * ‖signal R i (w i)‖ ^ 2 ≤ (signal R i (w i) i) ^ 2) :
    ∑ i, h i ≤ (k:ℝ) := by
  classical
  let K := Submodule.span ℝ (Set.range fun t => transform (colIndicator (R t)))
  have dim : Module.finrank ℝ K ≤ k := by
    simpa [K,Set.finrank] using
      (finrank_range_le_card (R:=ℝ) (fun t : Fin k => transform (colIndicator (R t))))
  have each (i : V) : h i ≤ (K.starProjection (basisVector i)) i := by
    have mem : signal R i (w i) ∈ K := by
      apply Submodule.sum_mem
      intro t _
      exact Submodule.smul_mem K _ (Submodule.subset_span (Set.mem_range_self t))
    exact le_of_mul_le_mul_right ((cert i).trans (coord_sq_le K i mem)) (pos i)
  calc
    _ ≤ ∑ i : V, (K.starProjection (basisVector i)) i := sum_le_sum (fun i _ => each i)
    _ = (Module.finrank ℝ K : ℝ) := trace_projection K
    _ ≤ (k:ℝ) := by exact_mod_cast dim

theorem jointBudget {k : Nat} (R : Fin k → Box) (w : V → Fin k → ℝ) (h : V → ℝ)
    (pos : ∀ i, 0 < ‖signal R i (w i)‖ ^ 2)
    (cert : ∀ i, h i * ‖signal R i (w i)‖ ^ 2 ≤ (signal R i (w i) i) ^ 2)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ i, (a * fee R i + b * h i) ≤ (a+b) * k := by
  rw [sum_add_distrib,←mul_sum,←mul_sum,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (feeBound R) ha)
    (mul_le_mul_of_nonneg_left (projectedBudget R w h pos cert) hb)
end Portfolio10007
