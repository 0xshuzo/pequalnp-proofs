import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_433 : (∀ d c q : ℕ, 3 ≤ d → max 16 ((2 * d * c + 2) ^ 2) ≤ Nat.log 2 q →
  let m := q
  let T := (2 * d - 3) * Nat.log 2 q - 1
  let L := 2 ^ T
  let r := 3 * d * (Nat.log 2 q + 1)
  let t := 4 * d - 1
  let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
  let M := d * s + 2 * d + 1
  let l := Nat.sqrt (Nat.log 2 q)
  let k := s + l * (l - 1)
  2 ≤ d ∧
  2 ≤ m ∧
  2 ≤ r ∧
  3 ≤ t ∧
  2 ≤ s ∧
  1 ≤ M ∧
  2 ^ T ≤ L ∧
  s < k ∧
  2 ≤ l ∧
  l * (l - 1) ≤ k - s ∧
  (2 * d - 3) * Nat.log 2 q ≤ T + 1 ∧
  2 * d * c + 2 ≤ l) := by
  intro d c q hd hq
  dsimp only
  have h16 : 16 ≤ Nat.log 2 q := le_trans (le_max_left _ _) hq
  have hsq : (2 * d * c + 2) ^ 2 ≤ Nat.log 2 q := le_trans (le_max_right _ _) hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at h16
  have hpow : 2 ^ Nat.log 2 q ≤ q := Nat.pow_log_le_self 2 hq0
  have h2q : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ Nat.log 2 q := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hl2 : 2 ≤ Nat.sqrt (Nat.log 2 q) := Nat.le_sqrt.mpr (by omega)
  have hlc : 2 * d * c + 2 ≤ Nat.sqrt (Nat.log 2 q) := Nat.le_sqrt.mpr (by nlinarith [hsq])
  have hll : 1 ≤ Nat.sqrt (Nat.log 2 q) * (Nat.sqrt (Nat.log 2 q) - 1) := by
    have : 1 ≤ Nat.sqrt (Nat.log 2 q) - 1 := by omega
    nlinarith
  have hr : 2 ≤ 3 * d * (Nat.log 2 q + 1) := by nlinarith
  refine ⟨by omega, h2q, hr, by omega, by omega, by omega, le_refl _, by omega, hl2, by omega, by omega, hlc⟩
