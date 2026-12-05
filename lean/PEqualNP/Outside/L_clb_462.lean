import Mathlib

namespace PEqualNP.Outside.L_clb_462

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

end PEqualNP.Outside.L_clb_462

theorem PEqualNP.Outside.L_clb_462 : ∀ d g q : ℕ, 2 ≤ d → 1 ≤ g →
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
  have he194 : 194 ≤ e := PEqualNP.Outside.L_clb_462.e_ge_194 e h58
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
  -- Now prove K4: 1024 * k * l ^ 4 * (e + 1) ^ 2 ≤ 2 ^ e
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
  -- Key bound on 2^a: 2^(4*a) >= 2^(e+13) * B >= 2^60 * (U^4 * (e+1)^2)^4 -> 2^a >= 2^15 * U^4 * (e+1)^2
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
  -- Bound the 4 parts of k = 2*r + (2*P*c0 + a - 1)/a + 3 + l*(l-1)
  -- Part 1: 1024 * (2*r) * l^4 * (e+1)^2 <= 2^e / 64 (i.e. * 64 <= 2^e)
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
  -- Part 2: 1024 * ((2*P*c0)/a) * l^4 * (e+1)^2 <= 15 * 2^e / 16 (actually bound (2*P*c0 + a - 1)/a <= (2*P*c0)/a + 1!)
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
  -- Part 3: 1024 * (4 + l*(l-1)) * l^4 * (e+1)^2 <= 2^e / 64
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
  -- Combine Parts 1, 2, 3!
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
