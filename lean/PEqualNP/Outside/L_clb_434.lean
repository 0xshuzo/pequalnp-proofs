import Mathlib
import PEqualNP.Defs

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_clb_434 :
  ∀ d c : ℕ, 3 ≤ d → ∃ q0 : ℕ, ∀ q : ℕ, q0 ≤ q →
    let m := q
    let T := (2 * d - 3) * Nat.log 2 q - 1
    let L := 2 ^ T
    let r := 3 * d * (Nat.log 2 q + 1)
    let t := 4 * d - 1
    let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
    let M := d * s + 2 * d + 1
    let l := Nat.sqrt (Nat.log 2 q)
    let k := s + l * (l - 1)
    (q ^ d) ^ c + T + 3 < (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l := by
  intro d c hd
  obtain ⟨P, hP⟩ : ∃ P, P = (2 * d - 1) * (4 * d - 3) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 4 * d * P + 6 * d + 1 := ⟨_, rfl⟩
  have lin : ∀ u, 7 ≤ u → 11 * (u + 1) ≤ 2 ^ u := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => norm_num
    | succ u hu ih => rw [pow_succ]; omega
  have poly : ∀ n, 77 ≤ n → (n + 1) ^ 11 ≤ 2 ^ n := by
    intro n hn
    have h1 : n + 1 ≤ 2 ^ (n / 11) := le_trans (by omega) (lin (n / 11) (by omega))
    calc (n + 1) ^ 11 ≤ (2 ^ (n / 11)) ^ 11 := Nat.pow_le_pow_left h1 11
      _ = 2 ^ (n / 11 * 11) := by rw [← pow_mul]
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self n 11)
  refine ⟨2 ^ (77 + 1024 * B ^ 2 + (2 * (d * c) + 2) ^ 2), ?_⟩
  intro q hq m T L r t s M l k
  have hT : T = (2 * d - 3) * Nat.log 2 q - 1 := rfl
  have hr : r = 3 * d * (Nat.log 2 q + 1) := rfl
  have hs : s = 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r := rfl
  have hl : l = Nat.sqrt (Nat.log 2 q) := rfl
  have hk : k = s + l * (l - 1) := rfl
  clear_value m T L r t s M l k
  rw [← hP] at hs
  have hq0 : q ≠ 0 := by
    have : 0 < 2 ^ (77 + 1024 * B ^ 2 + (2 * (d * c) + 2) ^ 2) := by positivity
    omega
  have hEN := Nat.le_log_of_pow_le (by norm_num) hq
  have hqE : 2 ^ Nat.log 2 q ≤ q := Nat.pow_log_le_self 2 hq0
  generalize hE : Nat.log 2 q = E at hT hr hl hEN hqE ⊢
  have h77 : 77 ≤ E := by omega
  have hBE : 1024 * B ^ 2 ≤ E := by omega
  have hcE : (2 * (d * c) + 2) ^ 2 ≤ E := by omega
  have hpoly : (E + 1) ^ 11 ≤ 2 ^ E := poly E h77
  have hl2 : l ^ 2 ≤ E := by rw [hl]; exact Nat.sqrt_le' E
  have hlc : 2 * (d * c) + 2 ≤ l := by rw [hl]; exact Nat.le_sqrt'.mpr hcE
  have hl1 : 0 < l := by omega
  have hll : l * (l - 1) ≤ E := le_trans (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hl2
  have hr1 : 1 ≤ r := by
    rw [hr]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (Nat.succ_pos _)
  have hk1 : 0 < k := by rw [hk, hs]; omega
  have hkB : k ≤ B * (E + 1) := by
    rw [hk, hB, hs, hr]
    have e1 : (4 * d * P + 6 * d + 1) * (E + 1) = 4 * d * P * E + 4 * d * P + 6 * d * E + 6 * d + E + 1 := by ring
    have e2 : 2 * (3 * d * (E + 1)) = 6 * d * E + 6 * d := by ring
    rw [e1, e2]
    omega
  have hl4 : l ^ 4 ≤ (E + 1) ^ 2 := by
    calc l ^ 4 = (l ^ 2) ^ 2 := by ring
      _ ≤ (E + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  obtain ⟨A, hA⟩ : ∃ A, A = 16 * k * l ^ 4 * (E + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hA]
  have hA1 : 0 < A := by
    rw [hA]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hk1) (pow_pos hl1 4)) (pow_pos (Nat.succ_pos _) 2)
  have hAB : A ≤ 16 * B * (E + 1) ^ 5 := by
    rw [hA]
    calc 16 * k * l ^ 4 * (E + 1) ^ 2 ≤ 16 * (B * (E + 1)) * (E + 1) ^ 2 * (E + 1) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hkB) hl4) le_rfl
      _ = 16 * B * (E + 1) ^ 5 := by ring
  have h4A : 4 * A ^ 2 ≤ q := by
    calc 4 * A ^ 2 ≤ 4 * (16 * B * (E + 1) ^ 5) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hAB 2)
      _ = 1024 * B ^ 2 * (E + 1) ^ 10 := by ring
      _ ≤ (E + 1) * (E + 1) ^ 10 := Nat.mul_le_mul_right _ (by omega)
      _ = (E + 1) ^ 11 := by ring
      _ ≤ 2 ^ E := hpoly
      _ ≤ q := hqE
  obtain ⟨x, hx⟩ : ∃ x, x = q / A := ⟨_, rfl⟩
  rw [← hx]
  have hdm := Nat.div_add_mod q A
  have hmA := Nat.mod_lt q hA1
  rw [← hx] at hdm
  have hAA : A ≤ A ^ 2 := Nat.le_self_pow (by norm_num) A
  have h2A : 2 * A ≤ q := by omega
  have h2 : q ≤ 2 * (x * A) := by
    have : A * x = x * A := Nat.mul_comm _ _
    omega
  have hcore : q ≤ x ^ 2 := by
    have h3 : q * q ≤ (2 * (x * A)) * (2 * (x * A)) := Nat.mul_le_mul h2 h2
    have h5 : (4 * A ^ 2) * q ≤ (4 * A ^ 2) * x ^ 2 := by
      calc (4 * A ^ 2) * q ≤ q * q := Nat.mul_le_mul_right q h4A
        _ ≤ (2 * (x * A)) * (2 * (x * A)) := h3
        _ = (4 * A ^ 2) * x ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_left h5 (Nat.mul_pos (by norm_num) (pow_pos hA1 2))
  have hx1 : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · rw [h] at hcore; simp at hcore; omega
    · exact h
  have hpow : q ^ (d * c + 1) ≤ x ^ l := by
    calc q ^ (d * c + 1) ≤ (x ^ 2) ^ (d * c + 1) := Nat.pow_le_pow_left hcore _
      _ = x ^ (2 * (d * c + 1)) := by rw [← pow_mul]
      _ ≤ x ^ l := Nat.pow_le_pow_right hx1 (by omega)
  have hBd : 6 * d + 1 ≤ B := by rw [hB]; omega
  have hB2 : B ≤ B ^ 2 := Nat.le_self_pow (by norm_num) B
  have hEd : 2 * d + 5 ≤ E := by omega
  have hTE : T ≤ 2 * d * E := by
    rw [hT]
    have := Nat.mul_le_mul_right E (show 2 * d - 3 ≤ 2 * d by omega)
    omega
  have hq2 : (E + 1) ^ 2 ≤ q :=
    le_trans (Nat.pow_le_pow_right (by omega) (by norm_num)) (le_trans hpoly hqE)
  have hTq : T + 5 ≤ q := by
    have h1 : (E + 1) * (2 * d + 6) ≤ (E + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
    have h2 : (E + 1) * (2 * d + 6) = 2 * d * E + 6 * E + 2 * d + 6 := by ring
    omega
  have hy1 : 1 ≤ q ^ (d * c) := Nat.one_le_pow _ _ (by omega)
  rw [← pow_mul]
  have hfin : q ^ (d * c) + T + 3 < q ^ (d * c + 1) := by
    rw [pow_succ]
    generalize q ^ (d * c) = y at hy1 ⊢
    have e1 : y * (q - 1) + y = y * q := by rw [← Nat.mul_succ]; congr 1; omega
    have e2 : 1 * (q - 1) ≤ y * (q - 1) := Nat.mul_le_mul_right (q - 1) hy1
    omega
  exact lt_of_lt_of_le hfin hpow
