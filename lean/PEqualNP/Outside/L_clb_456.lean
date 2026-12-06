import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_456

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

lemma l_clb_463 : ∀ d g q : ℕ, 2 ≤ d → 1 ≤ g →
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
      _ ≤ 2 ^ (e / 4 + 112) := pow18_step (e / 4) hm54
  calc 2 ^ 47 * g ^ 12 * d ^ 11 * (e + 1) ^ 18
      ≤ 2 ^ 47 * 2 ^ (12 * cg) * 2 ^ (11 * cd) * 2 ^ (e / 4 + 112) := by gcongr
    _ = 2 ^ (47 + 12 * cg + 11 * cd + (e / 4 + 112)) := by
        rw [← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)

private lemma e_ge_194 (e : ℕ) (h : 2 ^ 58 * (e + 1) ^ 18 ≤ 2 ^ e) : 194 ≤ e := by
  by_contra hlt
  push_neg at hlt
  by_cases h1 : e < 58
  · have h2 : 2 ^ 58 ≤ 2 ^ e := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) h
    have h3 : 58 ≤ e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 h2
    omega
  · by_cases h2 : e < 128
    · have h3 : 2 ^ 58 * 59 ^ 18 ≤ 2 ^ 127 :=
        calc 2 ^ 58 * 59 ^ 18
            ≤ 2 ^ 58 * (e + 1) ^ 18 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 18)
          _ ≤ 2 ^ e := h
          _ ≤ 2 ^ 127 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at h3
    · by_cases h3 : e < 184
      · have h4 : 2 ^ 58 * 129 ^ 18 ≤ 2 ^ 183 :=
          calc 2 ^ 58 * 129 ^ 18
              ≤ 2 ^ 58 * (e + 1) ^ 18 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 18)
            _ ≤ 2 ^ e := h
            _ ≤ 2 ^ 183 := Nat.pow_le_pow_right (by decide) (by omega)
        norm_num at h4
      · have h4 : 2 ^ 58 * 185 ^ 18 ≤ 2 ^ 193 :=
          calc 2 ^ 58 * 185 ^ 18
              ≤ 2 ^ 58 * (e + 1) ^ 18 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 18)
            _ ≤ 2 ^ e := h
            _ ≤ 2 ^ 193 := Nat.pow_le_pow_right (by decide) (by omega)
        norm_num at h4

lemma l_clb_462 : ∀ d g q : ℕ, 2 ≤ d → 1 ≤ g →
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
  2 ^ 47 * g ^ 12 * d ^ 11 * (e + 1) ^ 18 ≤ 2 ^ e →
  1 ≤ a ∧ 2 * a ≤ e + 2 ∧ a + 5 ≤ (2 * d - 2) * e ∧ 4 * c0 + 2 ≤ t ∧
  1024 * k * l ^ 4 * (e + 1) ^ 2 ≤ 2 ^ e := by
  intro d g q hd hg e c0 a m r t P s M l k T L hH
  have h58 : 2 ^ 58 * (e + 1) ^ 18 ≤ 2 ^ e := by
    have h1 : 2 ^ 11 ≤ d ^ 11 := Nat.pow_le_pow_left hd 11
    have h2 : 1 ≤ g ^ 12 := Nat.one_le_pow 12 g (by omega)
    calc 2 ^ 58 * (e + 1) ^ 18
        = 2 ^ 47 * 1 * 2 ^ 11 * (e + 1) ^ 18 := by ring
      _ ≤ 2 ^ 47 * g ^ 12 * d ^ 11 * (e + 1) ^ 18 := by gcongr
      _ ≤ 2 ^ e := hH
  have he194 : 194 ≤ e := e_ge_194 e h58
  set B := g ^ 4 * d ^ 5 * (e + 1) ^ 6 with hB_def
  set b := Nat.clog 2 B with hb_def
  have hBge : 2 ^ 50 ≤ B := by
    have h1 : 1 ≤ g ^ 4 := Nat.one_le_pow 4 g (by omega)
    have h2 : 2 ^ 5 ≤ d ^ 5 := Nat.pow_le_pow_left hd 5
    have h3 : 195 ^ 6 ≤ (e + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    have h4 : 2 ^ 50 ≤ 1 * 2 ^ 5 * 195 ^ 6 := by norm_num
    calc 2 ^ 50 ≤ 1 * 2 ^ 5 * 195 ^ 6 := h4
      _ ≤ g ^ 4 * d ^ 5 * (e + 1) ^ 6 := by gcongr
  have hBpos : 1 < B := lt_of_lt_of_le (by norm_num) hBge
  have hb50 : 50 ≤ b := by
    have h1 : 2 ^ 50 ≤ 2 ^ b := le_trans hBge (Nat.le_pow_clog (by decide) B)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 h1
  have hpowb_le : 2 ^ (b - 1) < B := by
    have h := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).1 (show b - 1 < Nat.clog 2 B by omega)
    exact h
  have hpowb_ge : B ≤ 2 ^ b := Nat.le_pow_clog (by decide) B
  have hpowb_ub : 2 ^ b ≤ 2 * B := by
    have h1 : 2 ^ b = 2 * 2 ^ (b - 1) := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    omega
  have hB2 : 2 ^ 47 * B ^ 2 ≤ 2 ^ e := by
    have hg1 : g ^ 8 ≤ g ^ 12 := Nat.pow_le_pow_right hg (by decide)
    have hd1 : d ^ 10 ≤ d ^ 11 := Nat.pow_le_pow_right (by omega) (by decide)
    have he1 : (e + 1) ^ 12 ≤ (e + 1) ^ 18 := Nat.pow_le_pow_right (by omega) (by decide)
    calc 2 ^ 47 * B ^ 2
        = 2 ^ 47 * g ^ 8 * d ^ 10 * (e + 1) ^ 12 := by rw [hB_def]; ring
      _ ≤ 2 ^ 47 * g ^ 12 * d ^ 11 * (e + 1) ^ 18 := by gcongr
      _ ≤ 2 ^ e := hH
  have h2b_le : 2 * b ≤ e - 46 := by
    have hlt : 2 ^ (47 + 2 * (b - 1)) < 2 ^ e := by
      calc 2 ^ (47 + 2 * (b - 1))
          = 2 ^ 47 * (2 ^ (b - 1)) ^ 2 := by rw [pow_add, mul_comm 2 (b - 1), pow_mul]
        _ < 2 ^ 47 * B ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpowb_le (by decide)) (by positivity)
        _ ≤ 2 ^ e := hB2
    have hlt2 : 47 + 2 * (b - 1) < e := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hlt
    omega
  have ha_ge : 1 ≤ a := by
    change 1 ≤ (e + 16 + b) / 4
    omega
  have h2a_le : 2 * a ≤ e + 2 := by
    change 2 * ((e + 16 + b) / 4) ≤ e + 2
    omega
  have ha_lt_T : a + 5 ≤ (2 * d - 2) * e := by
    have h2e : 2 * e ≤ (2 * d - 2) * e := Nat.mul_le_mul_right e (by omega)
    have ha_le : a ≤ e := by
      change (e + 16 + b) / 4 ≤ e
      omega
    omega
  have hc0_ge : 390 ≤ c0 := by
    change 390 ≤ d * (e + 1)
    nlinarith
  have ht_ge : 4 * c0 + 2 ≤ t := by
    have hexp : e - 12 - b ≤ 2 * (e + 2 - 2 * a) := by
      have h4a : 4 * a ≤ e + 16 + b := Nat.mul_div_le (e + 16 + b) 4
      omega
    have hsq : (4 * c0 + 2) ^ 2 ≤ t ^ 2 := by
      have h1 : (4 * c0 + 2) ^ 2 ≤ (5 * c0) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (5 * c0) ^ 2 * 2 ^ b ≤ 9 * 2 ^ (e - 12) := by
        have hstep1 : (5 * c0) ^ 2 * 2 ^ b ≤ 50 * g ^ 4 * d ^ 7 * (e + 1) ^ 8 := by
          calc (5 * c0) ^ 2 * 2 ^ b
              ≤ (5 * c0) ^ 2 * (2 * B) := Nat.mul_le_mul_left _ hpowb_ub
            _ = 50 * g ^ 4 * d ^ 7 * (e + 1) ^ 8 := by rw [hB_def]; change (5 * (d * (e + 1))) ^ 2 * (2 * (g ^ 4 * d ^ 5 * (e + 1) ^ 6)) = _; ring
        have hstep2 : 50 * g ^ 4 * d ^ 7 * (e + 1) ^ 8 ≤ 9 * 2 ^ 35 * g ^ 12 * d ^ 11 * (e + 1) ^ 18 := by
          have hg1 : g ^ 4 ≤ g ^ 12 := Nat.pow_le_pow_right hg (by decide)
          have hd1 : d ^ 7 ≤ d ^ 11 := Nat.pow_le_pow_right (by omega) (by decide)
          have he1 : (e + 1) ^ 8 ≤ (e + 1) ^ 18 := Nat.pow_le_pow_right (by omega) (by decide)
          have hc : 50 ≤ 9 * 2 ^ 35 := by norm_num
          calc 50 * g ^ 4 * d ^ 7 * (e + 1) ^ 8
              ≤ (9 * 2 ^ 35) * g ^ 12 * d ^ 11 * (e + 1) ^ 18 := by gcongr
            _ = 9 * 2 ^ 35 * g ^ 12 * d ^ 11 * (e + 1) ^ 18 := by ring
        have hstep3 : 2 ^ 35 * g ^ 12 * d ^ 11 * (e + 1) ^ 18 ≤ 2 ^ (e - 12) := by
          have hmul : 2 ^ 12 * (2 ^ 35 * g ^ 12 * d ^ 11 * (e + 1) ^ 18) ≤ 2 ^ 12 * 2 ^ (e - 12) := by
            rw [← pow_add, show 12 + (e - 12) = e by omega]
            calc 2 ^ 12 * (2 ^ 35 * g ^ 12 * d ^ 11 * (e + 1) ^ 18)
                = 2 ^ 47 * g ^ 12 * d ^ 11 * (e + 1) ^ 18 := by ring
              _ ≤ 2 ^ e := hH
          exact Nat.le_of_mul_le_mul_left hmul (by positivity)
        calc (5 * c0) ^ 2 * 2 ^ b
            ≤ 50 * g ^ 4 * d ^ 7 * (e + 1) ^ 8 := hstep1
          _ ≤ 9 * 2 ^ 35 * g ^ 12 * d ^ 11 * (e + 1) ^ 18 := hstep2
          _ = 9 * (2 ^ 35 * g ^ 12 * d ^ 11 * (e + 1) ^ 18) := by ring
          _ ≤ 9 * 2 ^ (e - 12) := Nat.mul_le_mul_left 9 hstep3
      have h3 : (5 * c0) ^ 2 ≤ 9 * 2 ^ (e - 12 - b) := by
        have hmul : (5 * c0) ^ 2 * 2 ^ b ≤ (9 * 2 ^ (e - 12 - b)) * 2 ^ b := by
          rw [mul_assoc, ← pow_add, show e - 12 - b + b = e - 12 by omega]
          exact h2
        exact Nat.le_of_mul_le_mul_right hmul (by positivity)
      calc (4 * c0 + 2) ^ 2
          ≤ (5 * c0) ^ 2 := h1
        _ ≤ 9 * 2 ^ (e - 12 - b) := h3
        _ ≤ 9 * 2 ^ (2 * (e + 2 - 2 * a)) := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) hexp)
        _ = (3 * 2 ^ (e + 2 - 2 * a)) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm (e + 2 - 2 * a) 2]; ring
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).1 hsq

  set U := g * c0 with hU_def
  have hU_ge : 390 ≤ U := by
    calc 390 ≤ 1 * 390 := by omega
      _ ≤ g * c0 := Nat.mul_le_mul hg hc0_ge
  have hl_eq : l = (2 * U + 5) / 6 := by
    change max 2 ((2 * g * c0 + 5) / 6) = (2 * (g * c0) + 5) / 6
    rw [mul_assoc]
    exact max_eq_right (by omega)
  have hl_ub : 300 * l ≤ 101 * U := by
    rw [hl_eq]
    have hdiv : 6 * ((2 * U + 5) / 6) ≤ 2 * U + 5 := Nat.mul_div_le (2 * U + 5) 6
    omega
  have hl_le_U : l ≤ U := by omega
  have hl4_ub : 300 ^ 4 * l ^ 4 ≤ 101 ^ 4 * U ^ 4 := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hl_ub 4

  have h4a_ge : e + 13 + b ≤ 4 * a := by
    change e + 13 + b ≤ 4 * ((e + 16 + b) / 4)
    omega
  have h2a_ge : 2 ^ 15 * U ^ 4 * (e + 1) ^ 2 ≤ 2 ^ a := by
    have h4 : (2 ^ 15 * U ^ 4 * (e + 1) ^ 2) ^ 4 ≤ (2 ^ a) ^ 4 := by
      have hU4 : (U ^ 4 * (e + 1) ^ 2) ^ 4 = g ^ 16 * d ^ 16 * (e + 1) ^ 24 := by
        rw [hU_def]; change ((g * (d * (e + 1))) ^ 4 * (e + 1) ^ 2) ^ 4 = _; ring
      calc (2 ^ 15 * U ^ 4 * (e + 1) ^ 2) ^ 4
          = 2 ^ 60 * (U ^ 4 * (e + 1) ^ 2) ^ 4 := by ring
        _ = 2 ^ 60 * (g ^ 16 * d ^ 16 * (e + 1) ^ 24) := by rw [hU4]
        _ = 2 ^ 13 * (2 ^ 47 * g ^ 12 * d ^ 11 * (e + 1) ^ 18) * (g ^ 4 * d ^ 5 * (e + 1) ^ 6) := by ring
        _ ≤ 2 ^ 13 * 2 ^ e * B := by rw [← hB_def]; gcongr
        _ ≤ 2 ^ 13 * 2 ^ e * 2 ^ b := Nat.mul_le_mul_left _ hpowb_ge
        _ = 2 ^ (e + 13 + b) := by rw [← pow_add, ← pow_add, show 13 + e + b = e + 13 + b by omega]
        _ ≤ 2 ^ (4 * a) := Nat.pow_le_pow_right (by decide) h4a_ge
        _ = (2 ^ a) ^ 4 := by rw [← pow_mul, mul_comm]
    exact (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).1 h4

  have hpart1 : 64 * (1024 * (2 * r) * l ^ 4 * (e + 1) ^ 2) ≤ 2 ^ e := by
    have hmul : (64 * (1024 * (2 * r) * l ^ 4 * (e + 1) ^ 2)) * 2 ^ a ≤ 2 ^ e * 2 ^ a := by
      have hr_eq : 2 * r * 2 ^ a = 24 * 2 ^ e := by
        change 2 * (3 * 2 ^ (e + 2 - a)) * 2 ^ a = 24 * 2 ^ e
        have ha_le : a ≤ e + 2 := by omega
        calc 2 * (3 * 2 ^ (e + 2 - a)) * 2 ^ a
            = 6 * (2 ^ (e + 2 - a) * 2 ^ a) := by ring
          _ = 6 * 2 ^ (e + 2) := by rw [← pow_add, show e + 2 - a + a = e + 2 by omega]
          _ = 24 * 2 ^ e := by rw [pow_add]; ring
      have h1 : 300 ^ 4 * ((64 * (1024 * (2 * r) * l ^ 4 * (e + 1) ^ 2)) * 2 ^ a)
          ≤ 300 ^ 4 * (2 ^ e * 2 ^ a) := by
        have hconst : 64 * 1024 * 24 * 101 ^ 4 ≤ 300 ^ 4 * 2 ^ 15 := by norm_num
        calc 300 ^ 4 * ((64 * (1024 * (2 * r) * l ^ 4 * (e + 1) ^ 2)) * 2 ^ a)
            = 64 * 1024 * (2 * r * 2 ^ a) * (300 ^ 4 * l ^ 4) * (e + 1) ^ 2 := by ring
          _ = 64 * 1024 * (24 * 2 ^ e) * (300 ^ 4 * l ^ 4) * (e + 1) ^ 2 := by rw [hr_eq]
          _ ≤ 64 * 1024 * (24 * 2 ^ e) * (101 ^ 4 * U ^ 4) * (e + 1) ^ 2 := by gcongr
          _ = (64 * 1024 * 24 * 101 ^ 4) * (2 ^ e * U ^ 4 * (e + 1) ^ 2) := by ring
          _ ≤ (300 ^ 4 * 2 ^ 15) * (2 ^ e * U ^ 4 * (e + 1) ^ 2) := Nat.mul_le_mul_right _ hconst
          _ = 300 ^ 4 * (2 ^ e * (2 ^ 15 * U ^ 4 * (e + 1) ^ 2)) := by ring
          _ ≤ 300 ^ 4 * (2 ^ e * 2 ^ a) := by gcongr
      exact Nat.le_of_mul_le_mul_left h1 (by positivity)
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)

  have hpart2 : 16 * (1024 * ((2 * P * c0) / a) * l ^ 4 * (e + 1) ^ 2) ≤ 15 * 2 ^ e := by
    have h2P : 2 * P ≤ t ^ 2 := by
      have h1 : 2 * ((t - 1) * (t - 2) / 2) ≤ (t - 1) * (t - 2) := Nat.mul_div_le _ 2
      have h2 : (t - 1) * (t - 2) ≤ t * t := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      rw [← pow_two] at h2
      exact le_trans h1 h2
    have ht2 : t ^ 2 * 2 ^ b ≤ 9 * 2 ^ (e - 9) := by
      have hexp : 2 * (e + 2 - 2 * a) + b ≤ e - 9 := by omega
      calc t ^ 2 * 2 ^ b
          = (3 * 2 ^ (e + 2 - 2 * a)) ^ 2 * 2 ^ b := rfl
        _ = 9 * (2 ^ (2 * (e + 2 - 2 * a)) * 2 ^ b) := by
            rw [mul_pow, ← pow_mul, mul_comm (e + 2 - 2 * a) 2]; ring
        _ = 9 * 2 ^ (2 * (e + 2 - 2 * a) + b) := by rw [← pow_add]
        _ ≤ 9 * 2 ^ (e - 9) := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) hexp)
    have h2Pc0_B : 2 * P * c0 * B ≤ 9 * c0 * 2 ^ (e - 9) := by
      calc 2 * P * c0 * B
          ≤ 2 * P * c0 * 2 ^ b := Nat.mul_le_mul_left _ hpowb_ge
        _ = (2 * P * 2 ^ b) * c0 := by ring
        _ ≤ (t ^ 2 * 2 ^ b) * c0 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2P)
        _ ≤ (9 * 2 ^ (e - 9)) * c0 := Nat.mul_le_mul_right _ ht2
        _ = 9 * c0 * 2 ^ (e - 9) := by ring
    have hB_fac : B = U ^ 4 * (e + 1) * c0 := by
      rw [hB_def, hU_def]
      change g ^ 4 * d ^ 5 * (e + 1) ^ 6 = (g * (d * (e + 1))) ^ 4 * (e + 1) * (d * (e + 1))
      ring
    have h2Pc0_U : 2 * P * c0 * (U ^ 4 * (e + 1)) ≤ 9 * 2 ^ (e - 9) := by
      have hmul : (2 * P * c0 * (U ^ 4 * (e + 1))) * c0 ≤ (9 * 2 ^ (e - 9)) * c0 := by
        calc (2 * P * c0 * (U ^ 4 * (e + 1))) * c0
            = 2 * P * c0 * (U ^ 4 * (e + 1) * c0) := by ring
          _ = 2 * P * c0 * B := by rw [← hB_fac]
          _ ≤ 9 * c0 * 2 ^ (e - 9) := h2Pc0_B
          _ = (9 * 2 ^ (e - 9)) * c0 := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    have ha_e : e + 1 ≤ 4 * a := by omega
    have hmul_a : (16 * (1024 * ((2 * P * c0) / a) * l ^ 4 * (e + 1) ^ 2)) * (300 ^ 4 * a)
        ≤ (15 * 2 ^ e) * (300 ^ 4 * a) := by
      have hdiv : ((2 * P * c0) / a) * a ≤ 2 * P * c0 := Nat.div_mul_le_self _ _
      have hconst : 16 * 2 * 9 * 4 * 101 ^ 4 ≤ 15 * 300 ^ 4 := by norm_num
      have hpow9 : 1024 * 2 ^ (e - 9) = 2 * 2 ^ e := by
        calc 1024 * 2 ^ (e - 9)
            = 2 * (2 ^ 9 * 2 ^ (e - 9)) := by ring
          _ = 2 * 2 ^ (9 + (e - 9)) := by rw [← pow_add]
          _ = 2 * 2 ^ e := by rw [show 9 + (e - 9) = e by omega]
      calc (16 * (1024 * ((2 * P * c0) / a) * l ^ 4 * (e + 1) ^ 2)) * (300 ^ 4 * a)
          = 16 * 1024 * (((2 * P * c0) / a) * a) * (300 ^ 4 * l ^ 4) * (e + 1) ^ 2 := by ring
        _ ≤ 16 * 1024 * (2 * P * c0) * (101 ^ 4 * U ^ 4) * (e + 1) ^ 2 := by gcongr
        _ = 16 * 1024 * 101 ^ 4 * (2 * P * c0 * (U ^ 4 * (e + 1))) * (e + 1) := by ring
        _ ≤ 16 * 1024 * 101 ^ 4 * (9 * 2 ^ (e - 9)) * (4 * a) := by gcongr
        _ = 16 * 9 * 4 * 101 ^ 4 * (1024 * 2 ^ (e - 9)) * a := by ring
        _ = 16 * 9 * 4 * 101 ^ 4 * (2 * 2 ^ e) * a := by rw [hpow9]
        _ = (16 * 2 * 9 * 4 * 101 ^ 4) * (2 ^ e * a) := by ring
        _ ≤ (15 * 300 ^ 4) * (2 ^ e * a) := Nat.mul_le_mul_right _ hconst
        _ = (15 * 2 ^ e) * (300 ^ 4 * a) := by ring
    exact Nat.le_of_mul_le_mul_right hmul_a (by positivity)

  have hpart3 : 64 * (1024 * (4 + l * (l - 1)) * l ^ 4 * (e + 1) ^ 2) ≤ 2 ^ e := by
    have h4l : 4 + l * (l - 1) ≤ 2 * U ^ 2 := by
      have h1 : l * (l - 1) ≤ U ^ 2 := by
        rw [pow_two]
        exact Nat.mul_le_mul hl_le_U (le_trans (Nat.sub_le _ _) hl_le_U)
      have h2 : 4 ≤ U ^ 2 := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ U ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hg1 : g ^ 6 ≤ g ^ 12 := Nat.pow_le_pow_right hg (by decide)
    have hd1 : d ^ 6 ≤ d ^ 11 := Nat.pow_le_pow_right (by omega) (by decide)
    have he1 : (e + 1) ^ 8 ≤ (e + 1) ^ 18 := Nat.pow_le_pow_right (by omega) (by decide)
    have hc : 64 * 1024 * 2 ≤ 2 ^ 47 := by norm_num
    calc 64 * (1024 * (4 + l * (l - 1)) * l ^ 4 * (e + 1) ^ 2)
        ≤ 64 * (1024 * (2 * U ^ 2) * U ^ 4 * (e + 1) ^ 2) := by gcongr
      _ = (64 * 1024 * 2) * g ^ 6 * d ^ 6 * (e + 1) ^ 8 := by rw [hU_def]; change _ = (64 * 1024 * 2) * g ^ 6 * d ^ 6 * (e + 1) ^ 8; change 64 * (1024 * (2 * (g * (d * (e + 1))) ^ 2) * (g * (d * (e + 1))) ^ 4 * (e + 1) ^ 2) = _; ring
      _ ≤ 2 ^ 47 * g ^ 12 * d ^ 11 * (e + 1) ^ 18 := by gcongr
      _ ≤ 2 ^ e := hH

  have hk_split : k ≤ 2 * r + (2 * P * c0) / a + (4 + l * (l - 1)) := by
    have hdiv : (2 * P * c0 + a - 1) / a ≤ (2 * P * c0) / a + 1 := by
      have h1 : 2 * P * c0 + a - 1 ≤ 2 * P * c0 + a := by omega
      calc (2 * P * c0 + a - 1) / a
          ≤ (2 * P * c0 + a) / a := Nat.div_le_div_right h1
        _ = (2 * P * c0) / a + 1 := Nat.add_div_right _ (by omega)
    change 2 * r + ((2 * P * c0 + a - 1) / a + 3) + l * (l - 1) ≤ _
    omega
  have hK4 : 1024 * k * l ^ 4 * (e + 1) ^ 2 ≤ 2 ^ e := by
    have hsum : 64 * (1024 * k * l ^ 4 * (e + 1) ^ 2) ≤ 64 * 2 ^ e := by
      calc 64 * (1024 * k * l ^ 4 * (e + 1) ^ 2)
          ≤ 64 * (1024 * (2 * r + (2 * P * c0) / a + (4 + l * (l - 1))) * l ^ 4 * (e + 1) ^ 2) := by gcongr
        _ = 64 * (1024 * (2 * r) * l ^ 4 * (e + 1) ^ 2)
            + 4 * (16 * (1024 * ((2 * P * c0) / a) * l ^ 4 * (e + 1) ^ 2))
            + 64 * (1024 * (4 + l * (l - 1)) * l ^ 4 * (e + 1) ^ 2) := by ring
        _ ≤ 2 ^ e + 4 * (15 * 2 ^ e) + 2 ^ e :=
            Nat.add_le_add (Nat.add_le_add hpart1 (Nat.mul_le_mul_left 4 hpart2)) hpart3
        _ ≤ 64 * 2 ^ e := by
            have h62 : 2 ^ e + 4 * (15 * 2 ^ e) + 2 ^ e = 62 * 2 ^ e := by ring
            rw [h62]
            exact Nat.mul_le_mul_right _ (by decide)
    exact Nat.le_of_mul_le_mul_left hsum (by positivity)
  exact ⟨ha_ge, h2a_le, ha_lt_T, ht_ge, hK4⟩

private lemma succ_pow_le_three_mul (n : ℕ) (hn : 1 ≤ n) : (n + 1) ^ n ≤ 3 * n ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
    calc (1 + 1 / (n : ℝ)) ^ n
        ≤ (Real.exp (1 / (n : ℝ))) ^ n := by
          apply pow_le_pow_left₀ (by positivity)
          linarith [Real.add_one_le_exp (1 / (n : ℝ))]
      _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp 1 := by field_simp [hn_pos.ne']
  have h2 : Real.exp 1 ≤ (3 : ℝ) := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have h3 : ((n + 1 : ℝ) / (n : ℝ)) ^ n ≤ 3 := by
    have heq : (n + 1 : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by field_simp [hn_pos.ne']
    rw [heq]
    exact le_trans h1 h2
  rw [div_pow] at h3
  have h4 : ((n + 1 : ℝ) ^ n) ≤ 3 * (n : ℝ) ^ n := by
    rwa [div_le_iff₀ (pow_pos hn_pos n)] at h3
  exact_mod_cast h4

private lemma pow_self_le_three_pow_mul_fact (n : ℕ) : n ^ n ≤ 3 ^ n * n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      calc (k + 1) ^ (k + 1)
          = (k + 1) * (k + 1) ^ k := by rw [pow_succ, mul_comm]
        _ ≤ (k + 1) * (3 * k ^ k) := Nat.mul_le_mul_left _ (succ_pow_le_three_mul k hk1)
        _ ≤ (k + 1) * (3 * (3 ^ k * k.factorial)) := by gcongr
        _ = 3 ^ (k + 1) * (k + 1).factorial := by
            rw [Nat.factorial_succ, pow_succ]
            ring

private lemma choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h1 : n.choose k * k.factorial ≤ n ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  exact le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)) h1

private lemma choose_mul_pow_le (q r : ℕ) (hq : q ≤ 2 ^ e1) (h : 3 * 2 ^ e2 = r)
    (he : e1 + 1 ≤ e2 + u) : 2 ^ r * q.choose r ≤ (2 ^ u) ^ r := by
  have hfact : q.choose r * r.factorial ≤ q ^ r := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow q r
  have hst : r ^ r ≤ 3 ^ r * r.factorial := pow_self_le_three_pow_mul_fact r
  have hmul : (2 ^ r * q.choose r) * (3 ^ r * r.factorial) ≤ (2 ^ u) ^ r * (3 ^ r * r.factorial) := by
    have hq2 : (2 * q) ^ r ≤ (2 ^ (e1 + 1)) ^ r := by
      apply Nat.pow_le_pow_left
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_right 2 hq
    have hq3 : (2 ^ (e1 + 1)) ^ r ≤ (2 ^ u) ^ r * (2 ^ e2) ^ r := by
      rw [← mul_pow, ← pow_add]
      apply Nat.pow_le_pow_left
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hr3 : (3 ^ r) * (2 ^ e2) ^ r = r ^ r := by
      rw [← mul_pow, h]
    calc (2 ^ r * q.choose r) * (3 ^ r * r.factorial)
        = 3 ^ r * (2 ^ r * (q.choose r * r.factorial)) := by ring
      _ ≤ 3 ^ r * (2 ^ r * q ^ r) := by gcongr
      _ = 3 ^ r * (2 * q) ^ r := by rw [mul_pow]
      _ ≤ 3 ^ r * (2 ^ (e1 + 1)) ^ r := Nat.mul_le_mul_left _ hq2
      _ ≤ 3 ^ r * ((2 ^ u) ^ r * (2 ^ e2) ^ r) := Nat.mul_le_mul_left _ hq3
      _ = (2 ^ u) ^ r * (3 ^ r * (2 ^ e2) ^ r) := by ring
      _ = (2 ^ u) ^ r * r ^ r := by rw [hr3]
      _ ≤ (2 ^ u) ^ r * (3 ^ r * r.factorial) := Nat.mul_le_mul_left _ hst
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

private lemma pow_lines_le (q d : ℕ) (hq : 2 ≤ q) (hd : 2 ≤ d) :
    q ^ (2 * d - 2) ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) := by
  have hpos : 0 < q * (q - 1) := Nat.mul_pos (by omega) (by omega)
  apply (Nat.le_div_iff_mul_le hpos).2
  have hqd1 : 1 ≤ q ^ d := Nat.one_le_pow d q (by omega)
  have hq2d : q ^ d ≤ q ^ (2 * d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul1 : q ^ (2 * d - 2) * (q * (q - 1)) = q ^ (2 * d) - q ^ (2 * d - 1) := by
    have h1 : q ^ (2 * d - 2) * q = q ^ (2 * d - 1) := by
      rw [← pow_succ, show 2 * d - 2 + 1 = 2 * d - 1 by omega]
    have h2 : q ^ (2 * d - 1) * q = q ^ (2 * d) := by
      rw [← pow_succ, show 2 * d - 1 + 1 = 2 * d by omega]
    rw [← mul_assoc, h1, Nat.mul_sub_left_distrib, h2, mul_one]
  have hmul2 : q ^ d * (q ^ d - 1) = q ^ (2 * d) - q ^ d := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, show d + d = 2 * d by omega]
  rw [hmul1, hmul2]
  exact Nat.sub_le_sub_left hq2d _

lemma l_clb_461 : ∀ d g q a : ℕ, 2 ≤ d → 1 ≤ g →
  let e := Nat.log 2 q
  let c0 := d * (e + 1)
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
  1 ≤ a → 2 * a ≤ e + 2 → a + 5 ≤ (2 * d - 2) * e → 4 * c0 + 2 ≤ t →
  1024 * k * l ^ 4 * (e + 1) ^ 2 ≤ 2 ^ e →
  2 ≤ d ∧ 2 ≤ m ∧ 2 ≤ r ∧ 3 ≤ t ∧ 2 ≤ s ∧ 1 ≤ M ∧
  2 * m * L ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
  16 * m < q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
  4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r < m ^ r ∧
  4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose t < m ^ (2 * t) ∧
  M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1) ∧
  4 * (q ^ d) ^ 2 * (q ^ d).choose s < m ^ M ∧
  2 ^ T ≤ L ∧ s < k ∧ 2 ≤ l ∧ l * (l - 1) ≤ k - s ∧
  (q ^ d * (q ^ d - 1) / 2) ^ g + T + 3 < (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l := by
  intro d g q a hd hg e c0 m r t P s M l k T L ha h2a haT ht_ge hK4
  have hl_ge : 2 ≤ l := le_max_left _ _
  have hm_ge : 2 ≤ m := by
    change 2 ≤ 2 ^ a
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
  have hr_ge : 2 ≤ r := by
    change 2 ≤ 3 * 2 ^ (e + 2 - a)
    have : 1 ≤ 2 ^ (e + 2 - a) := Nat.one_le_pow _ 2 (by decide)
    omega
  have ht_ge3 : 3 ≤ t := by
    change 3 ≤ 3 * 2 ^ (e + 2 - 2 * a)
    have : 1 ≤ 2 ^ (e + 2 - 2 * a) := Nat.one_le_pow _ 2 (by decide)
    omega
  have hs_ge : 2 ≤ s := by
    have h2r : 2 ≤ 2 * r := by omega
    exact le_trans h2r (Nat.le_add_right _ _)
  have hM_ge : 1 ≤ M := by
    change 1 ≤ (2 + c0 * (s + 2) + a - 1) / a
    apply (Nat.le_div_iff_mul_le (by omega : 0 < a)).2
    omega
  have hsk : s < k := by
    change s < s + l * (l - 1)
    have hll : 2 ≤ l * (l - 1) := by
      calc 2 = 2 * 1 := by decide
        _ ≤ l * (l - 1) := Nat.mul_le_mul hl_ge (by omega)
    omega
  have hks : l * (l - 1) ≤ k - s := by
    change l * (l - 1) ≤ s + l * (l - 1) - s
    omega
  have he15 : 15 ≤ e := by
    have hk2 : 2 ≤ k := by omega
    have h1 : 2 ^ 15 ≤ 2 ^ e := by
      calc 2 ^ 15 = 1024 * 2 * 2 ^ 4 * 1 ^ 2 := by norm_num
        _ ≤ 1024 * k * l ^ 4 * (e + 1) ^ 2 := by gcongr; omega
        _ ≤ 2 ^ e := hK4
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 h1
  have hq_ne : q ≠ 0 := by
    intro h0; subst h0; simp [e] at he15
  have h2e_le_q : 2 ^ e ≤ q := Nat.pow_log_le_self 2 hq_ne
  have hq_lt : q < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by decide) q
  have hq_ge2 : 2 ≤ q := by
    have : 2 ≤ 2 ^ e := le_trans (by decide : 2 ≤ 2 ^ 15) (Nat.pow_le_pow_right (by decide) he15)
    omega
  have hqd_lt : q ^ d < 2 ^ c0 := by
    calc q ^ d < (2 ^ (e + 1)) ^ d := Nat.pow_lt_pow_left hq_lt (by omega)
      _ = 2 ^ (d * (e + 1)) := by rw [← pow_mul, mul_comm]
  have hlines : q ^ (2 * d - 2) ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) :=
    pow_lines_le q d hq_ge2 hd
  have h2mL : 2 * m * L ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) := by
    have h1 : 2 * m * L = 2 ^ ((2 * d - 2) * e) := by
      change 2 * 2 ^ a * 2 ^ ((2 * d - 2) * e - a - 1) = 2 ^ ((2 * d - 2) * e)
      rw [← pow_succ', ← pow_add]
      congr 1; omega
    calc 2 * m * L = 2 ^ ((2 * d - 2) * e) := h1
      _ = (2 ^ e) ^ (2 * d - 2) := by rw [← pow_mul, mul_comm]
      _ ≤ q ^ (2 * d - 2) := Nat.pow_le_pow_left h2e_le_q _
      _ ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) := hlines
  have h16m : 16 * m < q ^ d * (q ^ d - 1) / (q * (q - 1)) := by
    have h1 : 16 * m = 2 ^ (a + 4) := by
      change 16 * 2 ^ a = 2 ^ (a + 4)
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, add_comm]
    calc 16 * m = 2 ^ (a + 4) := h1
      _ < 2 ^ (a + 5) := Nat.pow_lt_pow_right (by decide) (by omega)
      _ ≤ 2 ^ ((2 * d - 2) * e) := Nat.pow_le_pow_right (by decide) haT
      _ = (2 ^ e) ^ (2 * d - 2) := by rw [← pow_mul, mul_comm]
      _ ≤ q ^ (2 * d - 2) := Nat.pow_le_pow_left h2e_le_q _
      _ ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) := hlines
  have ht_le_r : t ≤ r := by
    change 3 * 2 ^ (e + 2 - 2 * a) ≤ 3 * 2 ^ (e + 2 - a)
    exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (by omega))
  have hrCount : 4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r < m ^ r := by
    have hch : 2 ^ r * q.choose r ≤ m ^ r :=
      choose_mul_pow_le q r (le_of_lt hq_lt) rfl (by omega)
    have hdiv_le : (q ^ d - 1) / (q - 1) ≤ q ^ d := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
    have hpref : 4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) < 2 ^ r := by
      have h1 : 4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) ≤ 4 * (q ^ d) ^ 3 := by
        calc 4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1))
            ≤ 4 * (q ^ d) ^ 2 * q ^ d := Nat.mul_le_mul_left _ hdiv_le
          _ = 4 * (q ^ d) ^ 3 := by ring
      have h2 : 4 * (q ^ d) ^ 3 < 2 ^ (2 + 3 * c0) := by
        calc 4 * (q ^ d) ^ 3
            < 4 * (2 ^ c0) ^ 3 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hqd_lt (by decide)) (by decide)
          _ = 2 ^ (2 + 3 * c0) := by
              rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm c0 3, ← pow_add]
      have h3 : 2 ^ (2 + 3 * c0) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
    by_cases hch0 : q.choose r = 0
    · rw [hch0, mul_zero]; positivity
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpref (Nat.pos_of_ne_zero hch0)) hch
  have htCount : 4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose t < m ^ (2 * t) := by
    have hch : 2 ^ t * q.choose t ≤ (2 ^ (2 * a)) ^ t :=
      choose_mul_pow_le q t (le_of_lt hq_lt) rfl (by omega)
    have hm2t : (2 ^ (2 * a)) ^ t = m ^ (2 * t) := by
      change (2 ^ (2 * a)) ^ t = (2 ^ a) ^ (2 * t)
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [hm2t] at hch
    have hdiv_le : q ^ d * (q ^ d - 1) / (q * (q - 1)) ≤ (q ^ d) ^ 2 := by
      calc q ^ d * (q ^ d - 1) / (q * (q - 1))
          ≤ q ^ d * (q ^ d - 1) := Nat.div_le_self _ _
        _ ≤ q ^ d * q ^ d := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = (q ^ d) ^ 2 := by ring
    have hpref : 4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) < 2 ^ t := by
      have h1 : 4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) ≤ 4 * (q ^ d) ^ 4 := by
        calc 4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1)))
            ≤ 4 * (q ^ d) ^ 2 * (q ^ d) ^ 2 := Nat.mul_le_mul_left _ hdiv_le
          _ = 4 * (q ^ d) ^ 4 := by ring
      have h2 : 4 * (q ^ d) ^ 4 < 2 ^ (2 + 4 * c0) := by
        calc 4 * (q ^ d) ^ 4
            < 4 * (2 ^ c0) ^ 4 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hqd_lt (by decide)) (by decide)
          _ = 2 ^ 2 * 2 ^ (4 * c0) := by rw [← pow_mul, mul_comm c0 4]; rfl
          _ = 2 ^ (2 + 4 * c0) := by rw [← pow_add]
      have h3 : 2 ^ (2 + 4 * c0) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
    by_cases hch0 : q.choose t = 0
    · rw [hch0, mul_zero]; positivity
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpref (Nat.pos_of_ne_zero hch0)) hch
  have hgap : M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1) := by
    change M * P ≤ s * (s - 1) / 2 - s * (r - 1)
    set X := (2 * P * c0 + a - 1) / a + 3
    have hX_ge : 3 ≤ X := Nat.le_add_left 3 _
    have hs_eq : s = 2 * r + X := rfl
    have hsr : 2 * (s * (r - 1)) ≤ s * (s - 1) := by
      have h1 : 2 * (r - 1) ≤ s - 1 := by omega
      calc 2 * (s * (r - 1)) = s * (2 * (r - 1)) := by ring
        _ ≤ s * (s - 1) := Nat.mul_le_mul_left s h1
    have hdiv_sub : s * (s - 1) / 2 - s * (r - 1) = (s * (s - 1) - 2 * (s * (r - 1))) / 2 := by
      omega
    have hnum : s * (s - 1) - 2 * (s * (r - 1)) = s * (X + 1) := by
      have h1 : 2 * (r - 1) + (X + 1) = s - 1 := by omega
      have h2 : s * (2 * (r - 1)) + s * (X + 1) = s * (s - 1) := by
        rw [← mul_add, h1]
      rw [show 2 * (s * (r - 1)) = s * (2 * (r - 1)) by ring]
      omega
    rw [hdiv_sub, hnum]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
    have hMa : M * a ≤ c0 * (s + 2) + a + 1 := by
      have h1 : a * ((2 + c0 * (s + 2) + a - 1) / a) ≤ 2 + c0 * (s + 2) + a - 1 :=
        Nat.mul_div_le _ _
      change ((2 + c0 * (s + 2) + a - 1) / a) * a ≤ _
      rw [mul_comm]; omega
    have hXa : 2 * P * c0 + 3 * a ≤ X * a := by
      have h1 : 2 * P * c0 ≤ ((2 * P * c0 + a - 1) / a) * a := by
        have hmod := Nat.div_add_mod (2 * P * c0 + a - 1) a
        have hlt := Nat.mod_lt (2 * P * c0 + a - 1) (by omega : 0 < a)
        rw [mul_comm] at hmod
        omega
      dsimp [X]; rw [add_mul]; omega
    have ha_le_c0 : a ≤ c0 := by
      have hc0_ge : 2 * (e + 1) ≤ c0 := Nat.mul_le_mul_right (e + 1) hd
      omega
    have hc0_pos : 1 ≤ c0 := by omega
    have hmul : (M * P * 2) * a ≤ (s * (X + 1)) * a := by
      have hL : (M * P * 2) * a ≤ 2 * P * (c0 * (s + 2) + a + 1) := by
        calc (M * P * 2) * a = 2 * P * (M * a) := by ring
          _ ≤ 2 * P * (c0 * (s + 2) + a + 1) := Nat.mul_le_mul_left _ hMa
      have hR : s * (2 * P * c0 + 4 * a) ≤ (s * (X + 1)) * a := by
        calc s * (2 * P * c0 + 4 * a)
            ≤ s * (X * a + a) := Nat.mul_le_mul_left s (by omega)
          _ = (s * (X + 1)) * a := by ring
      have h4as : 4 * (2 * P * c0 + 3 * a) ≤ 4 * (s * a) := by
        have h1 : X ≤ s := by omega
        have h2 : X * a ≤ s * a := Nat.mul_le_mul_right a h1
        omega
      have hPa : P * a ≤ P * c0 := Nat.mul_le_mul_left P ha_le_c0
      have hP1 : P ≤ P * c0 := Nat.le_mul_of_pos_right P hc0_pos
      have hmid : 2 * P * (c0 * (s + 2) + a + 1) ≤ s * (2 * P * c0 + 4 * a) := by
        have h_exp1 : 2 * P * (c0 * (s + 2) + a + 1) = s * (2 * P * c0) + 4 * (P * c0) + 2 * (P * a) + 2 * P := by ring
        have h_exp2 : s * (2 * P * c0 + 4 * a) = s * (2 * P * c0) + 4 * (s * a) := by ring
        rw [h_exp1, h_exp2]
        have : 4 * (P * c0) + 2 * (P * a) + 2 * P ≤ 8 * (P * c0) := by omega
        have h4as_eq : 4 * (2 * P * c0 + 3 * a) = 8 * (P * c0) + 12 * a := by ring
        rw [h4as_eq] at h4as
        have : 8 * (P * c0) ≤ 4 * (s * a) := by omega
        omega
      exact le_trans hL (le_trans hmid hR)
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hsCount : 4 * (q ^ d) ^ 2 * (q ^ d).choose s < m ^ M := by
    have hch : (q ^ d).choose s ≤ (q ^ d) ^ s := choose_le_pow (q ^ d) s
    have h1 : 4 * (q ^ d) ^ 2 * (q ^ d).choose s < 2 ^ (2 + c0 * (s + 2)) := by
      calc 4 * (q ^ d) ^ 2 * (q ^ d).choose s
          ≤ 4 * (q ^ d) ^ 2 * (q ^ d) ^ s := Nat.mul_le_mul_left _ hch
        _ = 4 * (q ^ d) ^ (s + 2) := by rw [pow_add]; ring
        _ < 4 * (2 ^ c0) ^ (s + 2) := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hqd_lt (by omega)) (by decide)
        _ = 2 ^ (2 + c0 * (s + 2)) := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
    have h2 : 2 + c0 * (s + 2) ≤ a * M := by
      change 2 + c0 * (s + 2) ≤ a * ((2 + c0 * (s + 2) + a - 1) / a)
      have hmod := Nat.div_add_mod (2 + c0 * (s + 2) + a - 1) a
      have hlt := Nat.mod_lt (2 + c0 * (s + 2) + a - 1) (by omega : 0 < a)
      omega
    have h3 : 2 ^ (2 + c0 * (s + 2)) ≤ m ^ M := by
      change 2 ^ (2 + c0 * (s + 2)) ≤ (2 ^ a) ^ M
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) h2
    exact lt_of_lt_of_le h1 h3
  have hfloor : (q ^ d * (q ^ d - 1) / 2) ^ g + T + 3 < (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l := by
    set D := 16 * k * l ^ 4 * (e + 1) ^ 2
    have hDpos : 0 < D := by dsimp [D]; positivity
    have hbase : 64 ≤ q / D := by
      apply (Nat.le_div_iff_mul_le hDpos).2
      calc 64 * D = 1024 * k * l ^ 4 * (e + 1) ^ 2 := by dsimp [D]; ring
        _ ≤ 2 ^ e := hK4
        _ ≤ q := h2e_le_q
    have hrhs : 2 ^ (6 * l) ≤ (q / D) ^ l := by
      calc 2 ^ (6 * l) = (2 ^ 6) ^ l := by rw [pow_mul]
        _ = 64 ^ l := by norm_num
        _ ≤ (q / D) ^ l := Nat.pow_le_pow_left hbase l
    have h6l : 2 * g * c0 ≤ 6 * l := by
      have h1 : (2 * g * c0 + 5) / 6 ≤ l := le_max_right _ _
      have hmod := Nat.div_add_mod (2 * g * c0 + 5) 6
      have hlt := Nat.mod_lt (2 * g * c0 + 5) (by decide : 0 < 6)
      omega
    have h1 : (q ^ d * (q ^ d - 1) / 2) ^ g < 2 ^ (2 * g * c0 - 1) := by
      have hqd_sq : q ^ d * (q ^ d - 1) / 2 < 2 ^ (2 * c0 - 1) := by
        have hle : q ^ d * (q ^ d - 1) < (2 ^ c0) ^ 2 := by
          calc q ^ d * (q ^ d - 1) ≤ q ^ d * q ^ d := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
            _ = (q ^ d) ^ 2 := by ring
            _ < (2 ^ c0) ^ 2 := Nat.pow_lt_pow_left hqd_lt (by decide)
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
        have hc0_pos : 1 ≤ c0 := Nat.mul_pos (by omega) (by omega)
        have hpow : 2 ^ (2 * c0 - 1) * 2 = (2 ^ c0) ^ 2 := by
          rw [← pow_succ, show 2 * c0 - 1 + 1 = 2 * c0 by omega, ← pow_mul, mul_comm c0 2]
        rw [hpow]
        exact hle
      have hpow_g : (q ^ d * (q ^ d - 1) / 2) ^ g < (2 ^ (2 * c0 - 1)) ^ g :=
        Nat.pow_lt_pow_left hqd_sq (by omega)
      have hexp : (2 * c0 - 1) * g ≤ 2 * g * c0 - 1 := by
        have hc0_pos : 1 ≤ c0 := Nat.mul_pos (by omega) (by omega)
        have hmul : (2 * c0 - 1) * g + g = 2 * g * c0 := by
          have hle_g : g ≤ 2 * c0 * g := by
            have := Nat.mul_le_mul_right g (by omega : 1 ≤ 2 * c0)
            simpa using this
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel hle_g]
          ring
        omega
      calc (q ^ d * (q ^ d - 1) / 2) ^ g
          < (2 ^ (2 * c0 - 1)) ^ g := hpow_g
        _ = 2 ^ ((2 * c0 - 1) * g) := by rw [← pow_mul]
        _ ≤ 2 ^ (2 * g * c0 - 1) := Nat.pow_le_pow_right (by decide) hexp
    have h2 : T + 3 ≤ 2 ^ (2 * g * c0 - 1) := by
      have hc0_ge : 2 * (e + 1) ≤ c0 := Nat.mul_le_mul_right (e + 1) hd
      have hT_le : T + 3 ≤ 2 * c0 := by
        have h1 : (2 * d - 2) * e + 4 ≤ 2 * (d * (e + 1)) := by
          have h2d : 2 * d - 2 ≤ 2 * d := by omega
          have hmul : (2 * d - 2) * e ≤ (2 * d) * e := Nat.mul_le_mul_right e h2d
          have hexp : 2 * (d * (e + 1)) = (2 * d) * e + 2 * d := by ring
          omega
        change (2 * d - 2) * e - a - 1 + 3 ≤ 2 * c0
        omega
      have hpow : 2 * c0 ≤ 2 ^ (2 * c0 - 1) := by
        have hlt := Nat.lt_two_pow_self (n := 2 * c0 - 1)
        have : 2 * c0 = (2 * c0 - 1) + 1 := by omega
        omega
      have hmono : 2 ^ (2 * c0 - 1) ≤ 2 ^ (2 * g * c0 - 1) := by
        apply Nat.pow_le_pow_right (by decide)
        have : 2 * c0 ≤ 2 * g * c0 := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left c0 hg)
        omega
      exact le_trans hT_le (le_trans hpow hmono)
    have hsum : (q ^ d * (q ^ d - 1) / 2) ^ g + T + 3 < 2 ^ (2 * g * c0) := by
      have hc0_pos : 1 ≤ c0 := Nat.mul_pos (by omega) (by omega)
      have h12 : (q ^ d * (q ^ d - 1) / 2) ^ g + (T + 3) < 2 ^ (2 * g * c0 - 1) + 2 ^ (2 * g * c0 - 1) :=
        Nat.add_lt_add_of_lt_of_le h1 h2
      have hdbl : 2 ^ (2 * g * c0 - 1) + 2 ^ (2 * g * c0 - 1) = 2 ^ (2 * g * c0) := by
        have hgc_pos : 1 ≤ g * c0 := Nat.mul_pos hg hc0_pos
        have h2gc_pos : 1 ≤ 2 * g * c0 := by
          rw [mul_assoc]; exact Nat.mul_pos (by decide) hgc_pos
        have h2p : 2 ^ (2 * g * c0) = 2 ^ (2 * g * c0 - 1) * 2 := by
          conv_lhs => rw [show 2 * g * c0 = (2 * g * c0 - 1) + 1 by omega]
          rw [pow_succ]
        omega
      omega
    exact lt_of_lt_of_le hsum (le_trans (Nat.pow_le_pow_right (by decide) h6l) hrhs)
  exact ⟨hd, hm_ge, hr_ge, ht_ge3, hs_ge, hM_ge, h2mL, h16m, hrCount, htCount, hgap, hsCount,
    le_rfl, hsk, hl_ge, hks, hfloor⟩

end PEqualNP.Outside.L_clb_456

theorem PEqualNP.Outside.L_clb_456 : (
  ∀ d g : ℕ, 2 ≤ d → 1 ≤ g → ∃ q0 : ℕ, ∀ q : ℕ, q0 ≤ q →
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
    2 ≤ d ∧ 2 ≤ m ∧ 2 ≤ r ∧ 3 ≤ t ∧ 2 ≤ s ∧ 1 ≤ M ∧
    2 * m * L ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
    16 * m < q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
    4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r < m ^ r ∧
    4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose t < m ^ (2 * t) ∧
    M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1) ∧
    4 * (q ^ d) ^ 2 * (q ^ d).choose s < m ^ M ∧
    2 ^ T ≤ L ∧ s < k ∧ 2 ≤ l ∧ l * (l - 1) ≤ k - s ∧
    (q ^ d * (q ^ d - 1) / 2) ^ g + T + 3 < (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l
  ) := by
  intro d g hd hg
  refine ⟨2 ^ (216 + 17 * Nat.clog 2 g + 16 * Nat.clog 2 d), ?_⟩
  intro q hq
  have he : 216 + 17 * Nat.clog 2 g + 16 * Nat.clog 2 d ≤ Nat.log 2 q :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) hq
  have h463 := PEqualNP.Outside.L_clb_456.l_clb_463 d g q hd hg he
  have h462 := PEqualNP.Outside.L_clb_456.l_clb_462 d g q hd hg h463
  exact PEqualNP.Outside.L_clb_456.l_clb_461 d g q _ hd hg h462.1 h462.2.1 h462.2.2.1 h462.2.2.2.1 h462.2.2.2.2
