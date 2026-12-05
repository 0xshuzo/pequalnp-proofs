import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_clb_428_aux

/-- The number of affine lines of `F_q^d` is at least `q^(2d-2)`. -/
theorem key (d q : ℕ) (hd : 3 ≤ d) (hq : 3 ≤ q) :
    q ^ (2 * d - 2) ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) := by
  have hq0 : 0 < q * (q - 1) := Nat.mul_pos (by omega) (by omega)
  rw [Nat.le_div_iff_mul_le hq0]
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 2 := ⟨d - 2, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have h1 : 2 * (c + 2) - 2 = c + c + 2 := by omega
  have h2 : p + 1 - 1 = p := by omega
  rw [h1, h2]
  have e1 : (p + 1) ^ (c + c + 2) = (p + 1) ^ c * (p + 1) ^ c * (p + 1) * (p + 1) := by ring
  have e2 : (p + 1) ^ (c + 2) = (p + 1) ^ c * (p + 1) * (p + 1) := by ring
  have hy1 : 1 ≤ (p + 1) ^ c := Nat.one_le_pow _ _ (by omega)
  rw [e1, e2]
  generalize (p + 1) ^ c = y at *
  have e3 : y * y * (p + 1) * (p + 1) * ((p + 1) * p)
      = (y * (p + 1) * (p + 1)) * (y * (p + 1) * p) := by ring
  rw [e3]
  apply Nat.mul_le_mul_left
  have e4 : y * (p + 1) * (p + 1) = y * (p + 1) * p + y * (p + 1) := by ring
  have h5 : 1 ≤ y * (p + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [e4]
  generalize y * (p + 1) * p = z at *
  generalize y * (p + 1) = w at *
  omega

end PEqualNP.Outside.L_clb_428_aux

theorem PEqualNP.Outside.L_clb_428 : ∀ d q : ℕ, 3 ≤ d → 3 ≤ q →
  let m := q
  let T := (2 * d - 3) * Nat.log 2 q - 1
  let L := 2 ^ T
  let r := 3 * d * (Nat.log 2 q + 1)
  let t := 4 * d - 1
  let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
  let M := d * s + 2 * d + 1
  let l := Nat.sqrt (Nat.log 2 q)
  let k := s + l * (l - 1)
  2 * m * L ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
  16 * m < q ^ d * (q ^ d - 1) / (q * (q - 1)) := by
  intro d q hd hq
  dsimp only
  have hK := PEqualNP.Outside.L_clb_428_aux.key d q hd hq
  have he1 : 1 ≤ Nat.log 2 q := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have he2 : 2 ^ Nat.log 2 q ≤ q := Nat.pow_log_le_self 2 (by omega)
  constructor
  · refine le_trans ?_ hK
    have hT : (2 * d - 3) * Nat.log 2 q - 1 + 1 = (2 * d - 3) * Nat.log 2 q := by
      have : 1 ≤ (2 * d - 3) * Nat.log 2 q :=
        Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      generalize (2 * d - 3) * Nat.log 2 q = X at *
      omega
    have hd2 : 2 * d - 3 + 1 = 2 * d - 2 := by omega
    calc 2 * q * 2 ^ ((2 * d - 3) * Nat.log 2 q - 1)
        = q * 2 ^ ((2 * d - 3) * Nat.log 2 q - 1 + 1) := by rw [pow_succ]; ring
      _ = q * (2 ^ Nat.log 2 q) ^ (2 * d - 3) := by rw [hT, ← pow_mul, mul_comm (2 * d - 3)]
      _ ≤ q * q ^ (2 * d - 3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he2 _)
      _ = q ^ (2 * d - 2) := by rw [← pow_succ', hd2]
  · refine lt_of_lt_of_le ?_ hK
    have h27 : 3 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
    calc 16 * q < q * q ^ 3 := by norm_num at h27; nlinarith
      _ = q ^ 4 := by ring
      _ ≤ q ^ (2 * d - 2) := Nat.pow_le_pow_right (by omega) (by omega)
