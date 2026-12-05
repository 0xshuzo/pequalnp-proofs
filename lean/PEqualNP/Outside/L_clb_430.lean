import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_430 : (∀ d q : ℕ, 3 ≤ d → 8 < q →
  let m := q
  let T := (2 * d - 3) * Nat.log 2 q - 1
  let L := 2 ^ T
  let r := 3 * d * (Nat.log 2 q + 1)
  let t := 4 * d - 1
  let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
  let M := d * s + 2 * d + 1
  let l := Nat.sqrt (Nat.log 2 q)
  let k := s + l * (l - 1)
  4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose t < m ^ (2 * t)) := by
  intro d q hd hq
  dsimp only
  have hq2 : 2 ≤ q := by omega
  have hden : 0 < q * (q - 1) := Nat.mul_pos (by omega) (by omega)
  have hC : q.choose (4 * d - 1) ≤ q ^ (4 * d - 1) := Nat.choose_le_pow ..

  have hq2le : q ≤ 2 * (q - 1) := by omega
  have hsq : q ^ 2 ≤ 2 * (q * (q - 1)) := by
    calc q ^ 2 = q * q := by ring
      _ ≤ q * (2 * (q - 1)) := Nat.mul_le_mul_left q hq2le
      _ = 2 * (q * (q - 1)) := by ring

  have hB : q ^ d * (q ^ d - 1) / (q * (q - 1)) ≤ 2 * q ^ (2 * d - 2) := by
    rw [Nat.div_le_iff_le_mul_add_pred hden]
    have h1 : q ^ d * (q ^ d - 1) ≤ q ^ (2 * d) := by
      calc q ^ d * (q ^ d - 1) ≤ q ^ d * q ^ d := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = q ^ (2 * d) := by rw [← pow_add]; ring_nf
    have h2 : q ^ (2 * d) = q ^ (2 * d - 2) * q ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hmain : q ^ d * (q ^ d - 1) ≤ 2 * q ^ (2 * d - 2) * (q * (q - 1)) := by
      calc q ^ d * (q ^ d - 1) ≤ q ^ (2 * d) := h1
        _ = q ^ (2 * d - 2) * q ^ 2 := h2
        _ ≤ q ^ (2 * d - 2) * (2 * (q * (q - 1))) := Nat.mul_le_mul_left _ hsq
        _ = 2 * q ^ (2 * d - 2) * (q * (q - 1)) := by ring
    have hcomm : q * (q - 1) * (2 * q ^ (2 * d - 2)) = 2 * q ^ (2 * d - 2) * (q * (q - 1)) := by ring
    omega

  have hA : 4 * (q ^ d) ^ 2 = 4 * q ^ (2 * d) := by rw [pow_mul]; ring_nf

  have hstep : 4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose (4 * d - 1)
      ≤ 4 * q ^ (2 * d) * (2 * q ^ (2 * d - 2)) * q ^ (4 * d - 1) := by
    have h1 : 4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) ≤ 4 * q ^ (2 * d) * (2 * q ^ (2 * d - 2)) := by
      rw [hA]
      exact Nat.mul_le_mul_left _ hB
    exact Nat.mul_le_mul h1 hC
  have hpow : 4 * q ^ (2 * d) * (2 * q ^ (2 * d - 2)) * q ^ (4 * d - 1) = 8 * q ^ (8 * d - 3) := by
    have e : q ^ (2 * d) * q ^ (2 * d - 2) * q ^ (4 * d - 1) = q ^ (8 * d - 3) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc 4 * q ^ (2 * d) * (2 * q ^ (2 * d - 2)) * q ^ (4 * d - 1)
          = 8 * (q ^ (2 * d) * q ^ (2 * d - 2) * q ^ (4 * d - 1)) := by ring
      _ = 8 * q ^ (8 * d - 3) := by rw [e]
  have hlast : 8 * q ^ (8 * d - 3) < q ^ (2 * (4 * d - 1)) := by
    have e2 : 2 * (4 * d - 1) = 8 * d - 2 := by omega
    rw [e2]
    have e3 : 8 * d - 2 = 8 * d - 3 + 1 := by omega
    rw [e3, pow_succ]
    have hpos : 0 < q ^ (8 * d - 3) := by positivity
    have : 8 * q ^ (8 * d - 3) < q * q ^ (8 * d - 3) := by
      exact Nat.mul_lt_mul_of_pos_right hq hpos
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  exact lt_of_le_of_lt (by rw [hpow] at hstep; exact hstep) hlast
