import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_239.Denominator

private def falling (k : ℕ) : ℤ :=
  (Finset.range k).prod fun j => 1 - 3 * (j : ℤ)

private def v (r c : ℕ) : ℤ :=
  ((4+r).choose c : ℤ) * falling (4+r-c)

private def minor2 (i j k l : ℕ) := v i k * v j l - v i l * v j k

/-- Laplace expansion of the four physical leading-jet rows, split by the first
two columns. The inputs include each Vandermonde's unit leading minor. -/
theorem determinant :
    minor2 0 1 0 1 * minor2 2 3 2 3 + minor2 2 3 0 1 * minor2 0 1 2 3 +
    minor2 0 2 0 1 * minor2 3 1 2 3 + minor2 3 1 0 1 * minor2 0 2 2 3 +
    minor2 0 3 0 1 * minor2 1 2 2 3 + minor2 1 2 0 1 * minor2 0 3 2 3 =
      50176000 := by decide

private theorem small (n : ℕ) (h : n^9 ∣ 50176000) : n < 8 := by
  have upper := Nat.le_of_dvd (by decide : 0 < 50176000) h
  by_contra! lower
  have hb : (8:ℕ)^9 ≤ n^9 := Nat.pow_le_pow_left lower 9
  omega

theorem half_integral (n : ℕ) (h : n^9 ∣ 50176000) : n = 1 ∨ n = 2 := by
  have hs := small n h
  interval_cases n <;> norm_num at *

theorem integral (n : ℕ) (h : n^15 ∣ 50176000) : n = 1 := by
  have hs := half_integral n (dvd_trans (pow_dvd_pow n (by decide : 9 ≤ 15)) h)
  rcases hs with rfl | rfl
  · rfl
  · norm_num at h

end PEqualNP.Outside.L_gct_239.Denominator
