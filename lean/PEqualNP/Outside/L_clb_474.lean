import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_474_aux

theorem bern (a n : ℕ) : a ^ (n + 1) + (n + 1) * a ^ n ≤ (a + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (a + 1) ^ (n + 1 + 1) = (a + 1) ^ (n + 1) * (a + 1) := pow_succ _ _
    have h2 : a ^ (n + 1 + 1) = a ^ (n + 1) * a := pow_succ _ _
    have h3 : a ^ (n + 1) = a ^ n * a := pow_succ _ _
    rw [h1, h2]
    have := Nat.mul_le_mul_right (a + 1) ih
    nlinarith [Nat.zero_le (a ^ n), Nat.zero_le a, Nat.zero_le n]

theorem two_mul_pow_le (c : ℕ) (hc : 1 ≤ c) : 2 * (c - 1) ^ c ≤ c ^ c := by
  rcases c with _ | b
  · omega
  · simp only [Nat.add_sub_cancel]
    have h := bern b b
    have h2 : b ^ (b + 1) = b ^ b * b := pow_succ _ _
    nlinarith [Nat.zero_le (b ^ b)]

end PEqualNP.Outside.L_clb_474_aux

open PEqualNP.Outside.L_clb_474_aux in
theorem PEqualNP.Outside.L_clb_474 : ∀ q q' k c : ℕ, 1 ≤ c →
  2 * c * (k * (Nat.log 2 (q * q') + 1) + 3) ≤ k * (k - 1) →
  8 * (q.choose k * q' ^ k * (c - 1) ^ (k * (k - 1) / 2)) < c ^ (k * (k - 1) / 2) := by
  intro q q' k c hc h
  set L := Nat.log 2 (q * q') with hL
  set m := k * (L + 1) + 3 with hm
  set N := k * (k - 1) / 2 with hN
  have hcm : c * m ≤ N := by
    rw [hN, Nat.le_div_iff_mul_le (by norm_num)]
    nlinarith
  have hm3 : 3 ≤ m := by omega
  have hNpos : 0 < N := by
    have : 1 * 3 ≤ c * m := Nat.mul_le_mul hc hm3
    omega

  have hqq : q * q' < 2 ^ (L + 1) := by
    rcases Nat.eq_zero_or_pos (q * q') with h0 | h0
    · rw [h0]; positivity
    · exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hk : k ≠ 0 := by
    rintro rfl; simp [hN] at hNpos
  have hA : q.choose k * q' ^ k < 2 ^ (k * (L + 1)) := by
    calc q.choose k * q' ^ k ≤ q ^ k * q' ^ k :=
          Nat.mul_le_mul_right _ (Nat.choose_le_pow q k)
      _ = (q * q') ^ k := (mul_pow q q' k).symm
      _ < (2 ^ (L + 1)) ^ k := Nat.pow_lt_pow_left hqq hk
      _ = 2 ^ (k * (L + 1)) := by rw [← pow_mul, mul_comm]
  have hB : 8 * (q.choose k * q' ^ k) < 2 ^ m := by
    rw [hm, pow_add]
    norm_num
    omega
  rcases Nat.lt_or_ge c 2 with hc1 | hc2
  · have : c = 1 := by omega
    subst this
    simp [Nat.zero_pow hNpos]
  · have hpos : 0 < (c - 1) ^ N := by
      exact Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))

    have hC : 2 ^ m * (c - 1) ^ (c * m) ≤ c ^ (c * m) := by
      have := Nat.pow_le_pow_left (two_mul_pow_le c (by omega)) m
      rw [mul_pow, ← pow_mul, ← pow_mul] at this
      exact this
    have hD : 2 ^ m * (c - 1) ^ N ≤ c ^ N := by
      obtain ⟨r, hr⟩ : ∃ r, N = c * m + r := ⟨N - c * m, by omega⟩
      rw [hr, pow_add c, pow_add (c - 1), ← mul_assoc]
      exact Nat.mul_le_mul hC (Nat.pow_le_pow_left (Nat.sub_le c 1) r)
    calc 8 * (q.choose k * q' ^ k * (c - 1) ^ N)
        = 8 * (q.choose k * q' ^ k) * (c - 1) ^ N := by ring
      _ < 2 ^ m * (c - 1) ^ N := Nat.mul_lt_mul_of_pos_right hB hpos
      _ ≤ c ^ N := hD
