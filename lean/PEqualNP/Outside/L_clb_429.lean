import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_429

lemma choose_mul_fact_le (q r : ℕ) : q.choose r * r.factorial ≤ q ^ r := by
  have := Nat.descFactorial_le_pow q r
  rw [Nat.descFactorial_eq_factorial_mul_choose] at this
  linarith

lemma two_pow_le_fact (r : ℕ) (hr : 23 ≤ r) : 2 ^ (2 * r + 2) ≤ r.factorial := by
  have h := @Nat.factorial_mul_pow_le_factorial 7 (r - 7)
  have e : 7 + (r - 7) = r := by omega
  rw [e] at h
  have h8 : 2 ^ (2 * r + 2) ≤ 8 ^ (r - 7) := by
    rw [show (8:ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have : 1 ≤ Nat.factorial 7 := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc 2 ^ (2 * r + 2) ≤ 8 ^ (r - 7) := h8
    _ ≤ Nat.factorial 7 * 8 ^ (r - 7) := Nat.le_mul_of_pos_left _ this
    _ ≤ r.factorial := h

lemma r_count (q d n : ℕ) (hlo : 2 ^ n ≤ q) (hhi : q < 2 ^ (n + 1)) (hd : 1 ≤ d)
    (hr : 23 ≤ 3 * d * (n + 1)) :
    4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose (3 * d * (n + 1)) <
      q ^ (3 * d * (n + 1)) := by
  obtain ⟨r, hrdef⟩ : ∃ r, r = 3 * d * (n + 1) := ⟨_, rfl⟩
  rw [← hrdef] at hr ⊢
  have hF := two_pow_le_fact r hr
  have hC := choose_mul_fact_le q r
  have hQ : (q ^ d - 1) / (q - 1) ≤ q ^ d := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hfpos : 0 < r.factorial := Nat.factorial_pos r
  have hq3 : q ^ (3 * d + r) < 2 ^ ((n + 1) * (3 * d + r)) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left hhi (by omega)
  have hexp : (n + 1) * (3 * d + r) = n * r + 2 * r := by
    rw [hrdef]; ring
  rw [hexp] at hq3
  have hqr : (2 ^ n) ^ r ≤ q ^ r := Nat.pow_le_pow_left hlo r
  refine lt_of_mul_lt_mul_right ?_ (Nat.zero_le r.factorial)
  calc 4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r * r.factorial
      = 4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * (q.choose r * r.factorial) := by ring
    _ ≤ 4 * (q ^ d) ^ 2 * q ^ d * q ^ r := by gcongr
    _ = 4 * q ^ (3 * d + r) := by ring
    _ < 4 * 2 ^ (n * r + 2 * r) := by omega
    _ = 2 ^ (n * r) * 2 ^ (2 * r + 2) := by ring
    _ ≤ 2 ^ (n * r) * r.factorial := by gcongr
    _ = (2 ^ n) ^ r * r.factorial := by rw [← pow_mul]
    _ ≤ q ^ r * r.factorial := by gcongr

end PEqualNP.Outside.L_clb_429

theorem PEqualNP.Outside.L_clb_429 : (
  ∀ d q : ℕ, 3 ≤ d → 2 ≤ Nat.log 2 q →
    let m := q
    let T := (2 * d - 3) * Nat.log 2 q - 1
    let L := 2 ^ T
    let r := 3 * d * (Nat.log 2 q + 1)
    let t := 4 * d - 1
    let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
    let M := d * s + 2 * d + 1
    let l := Nat.sqrt (Nat.log 2 q)
    let k := s + l * (l - 1)
    4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r < m ^ r
  ) := by
  intro d q hd hn
  intro m T L r t s M l k
  have hq0 : q ≠ 0 := by
    intro h; subst h; simp at hn
  have hlo : 2 ^ Nat.log 2 q ≤ q := Nat.pow_log_le_self 2 hq0
  have hhi : q < 2 ^ (Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  have hr : 23 ≤ 3 * d * (Nat.log 2 q + 1) := by nlinarith
  exact PEqualNP.Outside.L_clb_429.r_count q d (Nat.log 2 q) hlo hhi (by omega) hr
