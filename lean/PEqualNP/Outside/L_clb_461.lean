import Mathlib

namespace PEqualNP.Outside.L_clb_461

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

end PEqualNP.Outside.L_clb_461

theorem PEqualNP.Outside.L_clb_461 : ∀ d g q a : ℕ, 2 ≤ d → 1 ≤ g →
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
    PEqualNP.Outside.L_clb_461.pow_lines_le q d hq_ge2 hd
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
      PEqualNP.Outside.L_clb_461.choose_mul_pow_le q r (le_of_lt hq_lt) rfl (by omega)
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
      PEqualNP.Outside.L_clb_461.choose_mul_pow_le q t (le_of_lt hq_lt) rfl (by omega)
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
    have hch : (q ^ d).choose s ≤ (q ^ d) ^ s := PEqualNP.Outside.L_clb_461.choose_le_pow (q ^ d) s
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
