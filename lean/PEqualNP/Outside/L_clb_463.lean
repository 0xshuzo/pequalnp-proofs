import Mathlib

namespace PEqualNP.Outside.L_clb_463

private lemma pow18_step (m : ℕ) (hm : 54 ≤ m) : (4 * m + 4) ^ 18 ≤ 2 ^ (m + 112) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hlin : 220 * (4 * (k + 1) + 4) ≤ 224 * (4 * k + 4) := by omega
    have hpow : (220 * (4 * (k + 1) + 4)) ^ 18 ≤ (224 * (4 * k + 4)) ^ 18 :=
      Nat.pow_le_pow_left hlin 18
    rw [mul_pow, mul_pow] at hpow
    have hrat : (224 : ℕ) ^ 18 ≤ 2 * 220 ^ 18 := by norm_num
    have hmul : 220 ^ 18 * (4 * (k + 1) + 4) ^ 18 ≤ 220 ^ 18 * (2 * (4 * k + 4) ^ 18) :=
      calc 220 ^ 18 * (4 * (k + 1) + 4) ^ 18
          ≤ 224 ^ 18 * (4 * k + 4) ^ 18 := hpow
        _ ≤ (2 * 220 ^ 18) * (4 * k + 4) ^ 18 := Nat.mul_le_mul_right _ hrat
        _ = 220 ^ 18 * (2 * (4 * k + 4) ^ 18) := by ring
    have hstep : (4 * (k + 1) + 4) ^ 18 ≤ 2 * (4 * k + 4) ^ 18 :=
      Nat.le_of_mul_le_mul_left hmul (by positivity)
    calc (4 * (k + 1) + 4) ^ 18
        ≤ 2 * (4 * k + 4) ^ 18 := hstep
      _ ≤ 2 * 2 ^ (k + 112) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1 + 112) := by
          have : k + 1 + 112 = (k + 112) + 1 := by omega
          rw [this]; ring

end PEqualNP.Outside.L_clb_463

theorem PEqualNP.Outside.L_clb_463 : ∀ d g q : ℕ, 2 ≤ d → 1 ≤ g →
  let e := Nat.log 2 q
  let c0 := d * (e + 1)
  let a := (e + 16 + Nat.clog 2 (g ^ 4 * d ^ 5 * (e + 1) ^ 6)) / 4
  let m := 2 ^ a
  let r := 3 * 2 ^ (e + 2 - a)
  let t := 3 * 2 ^ (e + 2 - 2 * a)
  let P := (t - 1) * (t - 2) / 2
  let s := 2 * r + ((2 * P * c0 + a - 1) / a + 3)
  let M := (2 + c0 * (s + 2) + a - 1) / a
  let l := max 2 ((2 * g * c0 + 5) / 6)
  let k := s + l * (l - 1)
  let T := (2 * d - 2) * e - a - 1
  let L := 2 ^ T
  216 + 17 * Nat.clog 2 g + 16 * Nat.clog 2 d ≤ e →
  2 ^ 47 * g ^ 12 * d ^ 11 * (e + 1) ^ 18 ≤ 2 ^ e := by
  intro d g q _ _ e _ _ _ _ _ _ _ _ _ _ _ _ he
  set cg := Nat.clog 2 g
  set cd := Nat.clog 2 d
  have hg : g ≤ 2 ^ cg := Nat.le_pow_clog (by decide : 1 < 2) g
  have hd : d ≤ 2 ^ cd := Nat.le_pow_clog (by decide : 1 < 2) d
  have hg12 : g ^ 12 ≤ 2 ^ (12 * cg) := by
    calc g ^ 12 ≤ (2 ^ cg) ^ 12 := Nat.pow_le_pow_left hg 12
      _ = 2 ^ (12 * cg) := by rw [← pow_mul, mul_comm]
  have hd11 : d ^ 11 ≤ 2 ^ (11 * cd) := by
    calc d ^ 11 ≤ (2 ^ cd) ^ 11 := Nat.pow_le_pow_left hd 11
      _ = 2 ^ (11 * cd) := by rw [← pow_mul, mul_comm]
  have hm54 : 54 ≤ e / 4 := by omega
  have he18 : (e + 1) ^ 18 ≤ 2 ^ (e / 4 + 112) := by
    calc (e + 1) ^ 18 ≤ (4 * (e / 4) + 4) ^ 18 := Nat.pow_le_pow_left (by omega) 18
      _ ≤ 2 ^ (e / 4 + 112) := PEqualNP.Outside.L_clb_463.pow18_step (e / 4) hm54
  calc 2 ^ 47 * g ^ 12 * d ^ 11 * (e + 1) ^ 18
      ≤ 2 ^ 47 * 2 ^ (12 * cg) * 2 ^ (11 * cd) * 2 ^ (e / 4 + 112) := by gcongr
    _ = 2 ^ (47 + 12 * cg + 11 * cd + (e / 4 + 112)) := by
        rw [← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
