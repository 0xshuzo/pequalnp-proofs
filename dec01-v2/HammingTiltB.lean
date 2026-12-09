import Mathlib

namespace MatchingRectangleFloor.HammingTilt

/-- Integer-indexed Hamming-ball polynomial evaluated at one. -/
def volume (n z : ℕ) : ℚ := ∑ j ∈ Finset.range (z+1), (n.choose j : ℚ)

private theorem weighted (n z : ℕ) (hz : z ≤ n) :
    (4/5:ℚ)^z * volume n z ≤ (9/5:ℚ)^n := by
  let r : ℚ := 4/5
  change r^z * (∑ j ∈ Finset.range (z+1), (n.choose j : ℚ)) ≤ _
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range (z+1), r^j * (n.choose j : ℚ) := by
      apply Finset.sum_le_sum
      intro j hj
      have jz : j ≤ z := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have powle : r^z ≤ r^j := by
        have e : z=j+(z-j) := by omega
        conv_lhs => rw [e, pow_add]
        exact mul_le_of_le_one_right (by dsimp [r];positivity)
          (pow_le_one₀ (by norm_num [r]) (by norm_num [r]))
      exact mul_le_mul_of_nonneg_right powle (by positivity)
    _ ≤ ∑ j ∈ Finset.range (n+1), r^j * (n.choose j : ℚ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      intro j _ _
      dsimp [r]; positivity
    _ = (r+1)^n := by rw [add_pow]; simp
    _ = _ := by norm_num [r]

private theorem tilt (l z h : ℕ) (hz : 10*z ≤ 9*l) (hh : 80*h ≤ l) :
    (2:ℚ)^h * ((9/10:ℚ)^(2*l) * (5/4:ℚ)^z) ≤ 1 := by
  let q : ℚ := (9/10:ℚ)^(2*l) * (5/4:ℚ)^z
  have q80 : q^80 ≤ (1/2:ℚ)^l := by
    dsimp [q]
    rw [mul_pow, ← pow_mul, ← pow_mul]
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 5/4) (by omega : z*80 ≤ 72*l)
    calc
      _ ≤ (9/10:ℚ)^(160*l) * (5/4:ℚ)^(72*l) := by
        rw [show 2*l*80=160*l by omega]
        exact mul_le_mul_of_nonneg_left hp (by positivity)
      _ = ((9/10:ℚ)^160 * (5/4:ℚ)^72)^l := by simp only [mul_pow, ← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) _
  have main : ((2:ℚ)^h*q)^80 ≤ 1 := by
    rw [mul_pow, ← pow_mul]
    have p := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (by omega : h*80 ≤ l)
    calc
      _ ≤ (2:ℚ)^l * (1/2:ℚ)^l := mul_le_mul p q80 (by dsimp [q]; positivity) (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  by_contra ht
  have gt : 1<(2:ℚ)^h*q := lt_of_not_ge ht
  have large := pow_le_pow_right₀ gt.le (by decide : 1 ≤ 80)
  rw [pow_one] at large
  linarith

/-- At most 2^(-floor(l/80)) of the whole cube lies in this ball. -/
theorem ball (l : ℕ) : (2:ℚ)^(l/80)*volume (2*l) (9*l/10) ≤ (2:ℚ)^(2*l) := by
  let z := 9*l/10
  have w := weighted (2*l) z (by dsimp [z];omega)
  have b := tilt l z (l/80) (by dsimp [z];omega) (by omega)
  have s : (2:ℚ)^(l/80) * ((9/5:ℚ)^(2*l) * (5/4:ℚ)^z) ≤ (2:ℚ)^(2*l) := by
    have e : (9/5:ℚ)^(2*l) = (9/10:ℚ)^(2*l) * (2:ℚ)^(2*l) := by
      rw [← mul_pow];norm_num
    rw [e]
    calc
      _ = ((2:ℚ)^(l/80)*((9/10:ℚ)^(2*l)*(5/4:ℚ)^z))*(2:ℚ)^(2*l) := by ring
      _ ≤ 1*(2:ℚ)^(2*l) := mul_le_mul_of_nonneg_right b (by positivity)
      _ = _ := one_mul _
  have v : volume (2*l) z ≤ (9/5:ℚ)^(2*l)*(5/4:ℚ)^z := by
    have e : (4/5:ℚ)^z*(5/4:ℚ)^z=1 := by rw [← mul_pow];norm_num
    calc
      _ = ((4/5:ℚ)^z*volume (2*l) z)*(5/4:ℚ)^z := by rw [mul_right_comm,e,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right w (by positivity)
  exact (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (2:ℚ)^(l/80))).trans s

/-- Final passage from the finite counting inequality to the proposed constants. -/
theorem finish (m d t : ℕ) (bound : m ≤ 2^d) (leaves : t ≤ 3*2^d)
    (corrupt : 16 ≤ m → 2^(m/16/80) ≤ 180*t*(2*(m/16)+1)) : m ≤ 3400*d+13000 := by
  by_cases small : m<16
  · omega
  have hh := corrupt (by omega)
  have fac : 2*(m/16)+1 ≤ 2^d := (by omega : 2*(m/16)+1 ≤ m).trans bound
  have prod := Nat.mul_le_mul (Nat.mul_le_mul_left 180 leaves) fac
  have strict : 180*(3*2^d)*2^d < 2^(2*d+10) := by
    rw [pow_add, show 2*d=d+d by omega, pow_add]
    have p : 0 < (2:ℕ)^d*(2:ℕ)^d := by positivity
    norm_num
    nlinarith
  have hd : m/16/80 < 2*d+10 := by
    by_contra bad
    have h := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2*d+10 ≤ m/16/80)
    omega
  omega

end MatchingRectangleFloor.HammingTilt
