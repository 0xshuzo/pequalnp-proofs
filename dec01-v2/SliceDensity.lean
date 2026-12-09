import Mathlib

namespace MatchingRectangleFloor.SliceDensity
open Finset

private theorem positive_count (a b : ℕ) (H : ℚ) (hh : 0 < H) :
    max ((a : ℚ)/H - (b : ℚ)/H) 0 = ((a-b : ℕ) : ℚ)/H := by
  rw [← sub_div]
  by_cases small : a ≤ b
  · rw [Nat.sub_eq_zero_of_le small,Nat.cast_zero,zero_div,max_eq_right]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast small)) hh.le
  · have le : b ≤ a := by omega
    rw [Nat.cast_sub le,max_eq_left]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast le)) hh.le

/-- Average positive difference of local one/zero densities is the exact sum
of the positive count differences, divided by the slice normalization. -/
theorem conditional_mean {I : Type} [Fintype I] (a b : I → ℕ) (l C : ℚ)
    (hl : 0 < l) (hc : 0 < C) :
    (∑ i, max ((a i : ℚ)/(C/2) - (b i : ℚ)/(C/2)) 0)/(2*l) =
      ((∑ i, (a i-b i : ℕ) : ℕ):ℚ)/(l*C) := by
  simp_rw [positive_count _ _ (C/2) (by linarith)]
  rw [← sum_div,Nat.cast_sum]
  field_simp
  <;> ring

/-- Combining the actual fixed-weight majority dichotomy with the ball and
central-layer estimates bounds a single directional loss in rational units.
N is 2^(l/80), C the central layer size, and B the ball volume. -/
theorem local_loss (l C N B s z : ℕ) (hl : 0 < l) (hc : 0 < C) (hn : 0 < N)
    (all : z ≤ l*s) (shape : 5*z ≤ l*s ∨ s ≤ 9*B)
    (tail : N*B ≤ C*(2*l+1)) :
    (z:ℚ)/((l:ℚ)*C) ≤ (s:ℚ)/C/5 + 9*(2*(l:ℚ)+1)/N := by
  have lp : 0 < (l:ℚ) := by exact_mod_cast hl
  have cp : 0 < (C:ℚ) := by exact_mod_cast hc
  have np : 0 < (N:ℚ) := by exact_mod_cast hn
  rcases shape with small|few
  · have good : (z:ℚ)/((l:ℚ)*C) ≤ (s:ℚ)/C/5 := by
      apply (div_le_iff₀ (mul_pos lp cp)).mpr
      field_simp [cp.ne']
      have g : 5*(z:ℚ) ≤ (l:ℚ)*s := by exact_mod_cast small
      nlinarith
    exact good.trans (le_add_of_nonneg_right (by positivity))
  · have le : (z:ℚ)/((l:ℚ)*C) ≤ (s:ℚ)/C := by
      apply (div_le_div_iff₀ (mul_pos lp cp) cp).mpr
      have g : (z:ℚ) ≤ (l:ℚ)*s := by exact_mod_cast all
      nlinarith [mul_le_mul_of_nonneg_right g cp.le]
    have left := Nat.mul_le_mul_right N few
    have right := Nat.mul_le_mul_left 9 tail
    have bound : s*N ≤ (9*(2*l+1))*C := by
      calc
        s*N ≤ (9*B)*N := left
        _ = 9*(N*B) := by ring
        _ ≤ 9*(C*(2*l+1)) := right
        _ = _ := by ring
    have rare : (s:ℚ)/C ≤ 9*(2*(l:ℚ)+1)/N := by
      apply (div_le_div_iff₀ cp np).mpr
      exact_mod_cast bound
    exact le.trans (rare.trans (le_add_of_nonneg_left (by positivity)))

end MatchingRectangleFloor.SliceDensity
