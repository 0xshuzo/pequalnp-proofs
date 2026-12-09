import Mathlib

namespace MatchingRectangleFloor.Conditioning
open Finset

/-- An orbit averaging operation preserves a finite uniform total. Rotations
may vary freely with the averaging index, e.g. swap that coordinate with
the distinguished point inside a fixed local pool. -/
theorem reshuffle {S J : Type} [Fintype S] [Fintype J] (rot : J → Equiv.Perm S)
    (f : S → ℚ) : (∑ s, ∑ j, f (rot j s)) = (Fintype.card J : ℚ)*(∑ s, f s) := by
  rw [sum_comm]
  simp only [Equiv.sum_comp, sum_const, card_univ,nsmul_eq_mul]

/-- Lift the per-pool directional Hamming bound to a rectangle bias bound
by a finite Fubini argument. Y and its column weight q stay fixed under
the choices of a distinguished index. -/
theorem weighted_loss {S J : Type} [Fintype S] [Fintype J] [Nonempty J]
    (rot : J → Equiv.Perm S) (p loss q : S → ℚ) (δ : ℚ)
    (qbounds : ∀ s, 0 ≤ q s ∧ q s ≤ 1) (δnonneg : 0 ≤ δ)
    (pres : ∀ j s, q (rot j s) = q s)
    (localBound : ∀ s, (∑ j, loss (rot j s)) ≤
      (∑ j, p (rot j s))/5 + Fintype.card J*δ) :
    (∑ s, loss s*q s) ≤ (∑ s,p s*q s)/5 + Fintype.card S*δ := by
  let c : ℚ := Fintype.card J
  have hc : 0 < c := by dsimp [c]; exact_mod_cast Fintype.card_pos
  have pt (s : S) : (∑ j, loss (rot j s)*q (rot j s)) ≤
      (∑ j, p (rot j s)*q (rot j s))/5 + c*δ := by
    simp only [pres,← sum_mul]
    have hb := mul_le_mul_of_nonneg_right (localBound s) (qbounds s).1
    have hu := mul_le_mul_of_nonneg_left (qbounds s).2 (mul_nonneg hc.le δnonneg)
    change (∑ j, loss (rot j s))*q s ≤ ((∑ j, p (rot j s))/5 + c*δ)*q s at hb
    nlinarith
  have both := sum_le_sum (s:=univ) (fun s _ => pt s)
  rw [sum_add_distrib,← sum_div] at both
  rw [reshuffle rot (fun s => loss s*q s), reshuffle rot (fun s => p s*q s)] at both
  simp only [sum_const,card_univ,nsmul_eq_mul] at both
  apply (le_of_mul_le_mul_left ?_ hc)
  change c * (∑ s, loss s*q s) ≤ c*((∑ s,p s*q s)/5 + Fintype.card S*δ)
  change c * (∑ s, loss s*q s) ≤ c*(∑ s,p s*q s)/5 + (Fintype.card S:ℚ)*(c*δ) at both
  linarith

end MatchingRectangleFloor.Conditioning
