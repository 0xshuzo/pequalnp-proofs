import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_393_aux

theorem poly_le_two_pow (C k : ℕ) : ∃ N, ∀ n, N ≤ n → C * (n + 1) ^ k ≤ 2 ^ n := by
  have h := ((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
    (by norm_num : (1 : ℝ) < 2)).comp_tendsto (Filter.tendsto_add_atTop_nat 1)).bound
    (c := 1 / (2 * (C + 1))) (by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  simp only [Function.comp_apply, norm_pow, Real.norm_natCast, Real.norm_ofNat] at h1
  have hC : (0 : ℝ) < 2 * (C + 1) := by positivity
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hC] at h1
  have h2 : ((C * (n + 1) ^ k : ℕ) : ℝ) ≤ 2 ^ n := by
    push_cast at h1 ⊢
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ n + 1) k, pow_succ (2 : ℝ) n]
  exact_mod_cast h2

theorem four_mul_two_pow_le_factorial {r : ℕ} (hr : 6 ≤ r) : 4 * 2 ^ r ≤ r.factorial := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [Nat.factorial_succ, pow_succ]
    nlinarith

theorem mul_choose_lt {Q r X Y : ℕ} (hQ : 0 < Q) (hY : 0 < Y) (h : X < r.factorial * Y) :
    X * Q.choose r < Q ^ r * Y := by
  rcases Nat.eq_zero_or_pos (Q.choose r) with h0 | h0
  · rw [h0, mul_zero]
    positivity
  · calc X * Q.choose r < r.factorial * Y * Q.choose r := Nat.mul_lt_mul_of_pos_right h h0
      _ = Q.descFactorial r * Y := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      _ ≤ Q ^ r * Y := Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow Q r)

theorem lines_bounds {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    q ^ (2 * d - 2) ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
      q ^ d * (q ^ d - 1) / (q * (q - 1)) ≤ q ^ (2 * d - 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [show 2 * (e + 1) - 2 = e + e by omega, show 2 * (e + 1) - 1 = e + e + 1 by omega,
    pow_succ, pow_succ, pow_add]
  have ha : 1 ≤ q ^ e := Nat.one_le_pow _ _ (by omega)
  generalize q ^ e = a at ha ⊢
  have hq' : 0 < q * (q - 1) := Nat.mul_pos (by omega) (by omega)
  have hb : 1 ≤ a * q := by nlinarith
  constructor
  · rw [Nat.le_div_iff_mul_le hq']
    zify [hb, (by omega : 1 ≤ q)]
    nlinarith
  · apply Nat.div_le_of_le_mul
    calc a * q * (a * q - 1) ≤ q * 1 * (a * a * q) := by
          rw [show q * 1 * (a * a * q) = a * q * (a * q) by ring]
          exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ q * (q - 1) * (a * a * q) := by gcongr; omega

theorem pair_count {d a R : ℕ} (hd : 1 ≤ d) (hR : 1 ≤ R) :
    (d * (4 * d * a + 2 * R) + 2 * d + 1) * a ≤
      (4 * d * a + 2 * R) * (4 * d * a + 2 * R - 1) / 2 - (4 * d * a + 2 * R) * (R - 1) := by
  obtain ⟨R, rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  have e1 : (4 * d * a + 2 * (R + 1)) * (4 * d * a + 2 * (R + 1) - 1) / 2 =
      (2 * d * a + R + 1) * (4 * d * a + 2 * R + 1) := by
    rw [show 4 * d * a + 2 * (R + 1) - 1 = 4 * d * a + 2 * R + 1 by omega,
      show (4 * d * a + 2 * (R + 1)) * (4 * d * a + 2 * R + 1) =
        2 * ((2 * d * a + R + 1) * (4 * d * a + 2 * R + 1)) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have e2 : (2 * d * a + R + 1) * (4 * d * a + 2 * R + 1) - (4 * d * a + 2 * (R + 1)) * R =
      (2 * d * a + R + 1) * (4 * d * a + 1) :=
    Nat.sub_eq_of_eq_add (by ring)
  rw [e1, Nat.add_sub_cancel, e2]
  nlinarith [Nat.mul_le_mul_right a hd]

theorem le_sq_div {q D : ℕ} (hD : 1 ≤ D) (h : 4 * D ^ 2 ≤ q) :
    4 * D ≤ q / D ∧ q ≤ (q / D) ^ 2 := by
  have h1 : q < D * (q / D + 1) := Nat.lt_mul_div_succ q hD
  have h2 : 4 * D ≤ q / D := by
    have : D * (4 * D) < D * (q / D + 1) := by nlinarith
    have := Nat.lt_of_mul_lt_mul_left this
    omega
  exact ⟨h2, by nlinarith [Nat.mul_le_mul_right (q / D) h2]⟩

theorem add_lt_mul {P T q : ℕ} (hP : 1 ≤ P) (hT : T + 5 ≤ q) : P + T + 3 < P * q := by
  nlinarith [Nat.mul_le_mul_left P hT, Nat.mul_le_mul_right T hP]

end PEqualNP.Outside.L_clb_393_aux

theorem PEqualNP.Outside.L_clb_393 :
(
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
  2 ≤ d ∧ 2 ≤ m ∧ 2 ≤ r ∧ 3 ≤ t ∧ 2 ≤ s ∧ 1 ≤ M ∧
  2 * m * L ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
  16 * m < q ^ d * (q ^ d - 1) / (q * (q - 1)) ∧
  4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r < m ^ r ∧
  4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose t < m ^ (2 * t) ∧
  M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1) ∧
  4 * (q ^ d) ^ 2 * (q ^ d).choose s < m ^ M ∧
  2 ^ T ≤ L ∧ s < k ∧ 2 ≤ l ∧ l * (l - 1) ≤ k - s ∧
  (2 * d - 3) * Nat.log 2 q ≤ T + 1 ∧ 2 * d * c + 2 ≤ l ∧
  (q ^ d) ^ c + T + 3 < (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l
) := by
  intro d c hd

  obtain ⟨N, hN⟩ := L_clb_393_aux.poly_le_two_pow
    (4 * (16 * (4 * d * ((2 * d - 1) * (4 * d - 3)) + 6 * d + 1)) ^ 2) 10
  refine ⟨2 ^ max N (max ((2 * d * c + 2) ^ 2) 4), fun q hq => ?_⟩
  have hn := Nat.le_log_of_pow_le (by norm_num) hq
  have hq0 : 2 ^ Nat.log 2 q ≤ q :=
    Nat.pow_log_le_self 2 (by have := Nat.one_le_two_pow.trans hq; omega)
  have hq1 : q < 2 ^ (Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  generalize Nat.log 2 q = n at hn hq0 hq1 ⊢
  simp only [max_le_iff] at hn
  obtain ⟨hnN, hnc, hn4⟩ := hn
  intro m T L r t s M l k
  have hq16 : 16 ≤ q :=
    le_trans (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hn4) hq0
  have hq2 : 2 ≤ q := by omega
  have hl : 2 ≤ l := Nat.le_sqrt.2 (by omega)
  have hlc : 2 * d * c + 2 ≤ l := Nat.le_sqrt'.2 hnc
  have hll : l * l ≤ n := Nat.sqrt_le n
  have hr : 9 ≤ r := by show 9 ≤ 3 * d * (n + 1); nlinarith
  have hT : T + 1 = (2 * d - 3) * n := Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))
  have hs2 : 2 ≤ s := by show 2 ≤ _ + 2 * r; omega
  obtain ⟨hNL1, hNL2⟩ := L_clb_393_aux.lines_bounds hq2 (by omega : 1 ≤ d)
  refine ⟨by omega, hq2, by omega, by show 3 ≤ 4 * d - 1; omega, hs2,
    by show 1 ≤ d * s + 2 * d + 1; omega, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl, ?_, hl, ?_,
    hT.ge, hlc, ?_⟩
  ·
    calc 2 * q * 2 ^ T = q * (2 ^ n) ^ (2 * d - 3) := by
          rw [← pow_mul, mul_comm n, ← hT, pow_succ]; ring
      _ ≤ q * q ^ (2 * d - 3) := by gcongr
      _ = q ^ (2 * d - 2) := by rw [← pow_succ']; congr 1; omega
      _ ≤ _ := hNL1
  · calc 16 * q < q ^ 3 := by rw [pow_succ, pow_two]; nlinarith
      _ ≤ q ^ (2 * d - 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := hNL1
  ·
    have hqd : 1 ≤ q ^ d := Nat.one_le_pow _ _ (by omega)
    have hX : 4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) < r.factorial * 1 := by
      calc 4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) < 4 * (q ^ d) ^ 2 * q ^ d :=
            Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
              (by positivity)
        _ = 4 * (q ^ d) ^ 3 := by ring
        _ ≤ 4 * ((2 ^ (n + 1)) ^ d) ^ 3 := by gcongr
        _ = 4 * 2 ^ (3 * d * (n + 1)) := by rw [← pow_mul, ← pow_mul]; ring_nf
        _ ≤ r.factorial := L_clb_393_aux.four_mul_two_pow_le_factorial (by omega)
        _ = r.factorial * 1 := (mul_one _).symm
    have := L_clb_393_aux.mul_choose_lt (Q := q) (by omega) one_pos hX
    rwa [mul_one] at this
  ·
    have hX : 4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) <
        t.factorial * q ^ t := by
      calc 4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) ≤
            4 * (q ^ d) ^ 2 * q ^ (2 * d - 1) := by gcongr
        _ = 4 * q ^ t := by
            rw [mul_assoc, ← pow_mul, ← pow_add]
            congr 2
            show d * 2 + (2 * d - 1) = 4 * d - 1
            omega
        _ < t.factorial * q ^ t :=
            Nat.mul_lt_mul_of_pos_right
              (lt_of_lt_of_le (by show 4 < 4 * d - 1; omega) (Nat.self_le_factorial t))
              (pow_pos (by omega) _)
    have := L_clb_393_aux.mul_choose_lt (Q := q) (by omega) (pow_pos (by omega) _) hX
    show _ < q ^ (2 * t)
    rwa [two_mul, pow_add]
  · have ht2 : (t - 1) * (t - 2) / 2 = (2 * d - 1) * (4 * d - 3) := by
      show (4 * d - 1 - 1) * (4 * d - 1 - 2) / 2 = _
      rw [show 4 * d - 1 - 1 = 2 * (2 * d - 1) by omega, show 4 * d - 1 - 2 = 4 * d - 3 by omega,
        mul_assoc]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [ht2]
    exact L_clb_393_aux.pair_count (a := (2 * d - 1) * (4 * d - 3)) (R := r) (by omega) (by omega)
  ·
    have hX : 4 * (q ^ d) ^ 2 < s.factorial * q ^ (2 * d + 1) := by
      have hs : 2 ≤ s.factorial := le_trans hs2 (Nat.self_le_factorial s)
      have hp : 0 < q ^ (2 * d) := pow_pos (by omega) _
      rw [← pow_mul, mul_comm d 2, pow_succ]
      nlinarith [Nat.mul_le_mul hs hq16]
    have := L_clb_393_aux.mul_choose_lt (Q := q ^ d) (r := s) (pow_pos (by omega) _)
      (pow_pos (by omega) _) hX
    show _ < q ^ (d * s + 2 * d + 1)
    rwa [show d * s + 2 * d + 1 = d * s + (2 * d + 1) by ring, pow_add, pow_mul]
  · show s < s + l * (l - 1)
    have : 0 < l * (l - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  · show l * (l - 1) ≤ s + l * (l - 1) - s
    rw [Nat.add_sub_cancel_left]
  ·

    have hk : k ≤ (4 * d * ((2 * d - 1) * (4 * d - 3)) + 6 * d + 1) * (n + 1) := by
      show 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * (3 * d * (n + 1)) + l * (l - 1) ≤ _
      have : l * (l - 1) ≤ n := le_trans (Nat.mul_le_mul_left l (Nat.sub_le l 1)) hll
      nlinarith [Nat.zero_le (4 * d * ((2 * d - 1) * (4 * d - 3)) * n)]
    have hsr : 2 * (3 * d * (n + 1)) ≤ k := by
      show _ ≤ 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * (3 * d * (n + 1)) + l * (l - 1)
      omega
    clear_value m T L r t s M l k
    generalize 4 * d * ((2 * d - 1) * (4 * d - 3)) = A at hN hk
    have hl4 : l ^ 4 ≤ (n + 1) ^ 2 :=
      calc l ^ 4 = (l * l) ^ 2 := by ring
        _ ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hD4 : 4 * (16 * k * l ^ 4 * (n + 1) ^ 2) ^ 2 ≤ q :=
      calc 4 * (16 * k * l ^ 4 * (n + 1) ^ 2) ^ 2
          ≤ 4 * (16 * ((A + 6 * d + 1) * (n + 1)) * (n + 1) ^ 2 * (n + 1) ^ 2) ^ 2 := by gcongr
        _ = 4 * (16 * (A + 6 * d + 1)) ^ 2 * (n + 1) ^ 10 := by ring
        _ ≤ 2 ^ n := hN n hnN
        _ ≤ q := hq0
    have hkD : k ≤ 16 * k * l ^ 4 * (n + 1) ^ 2 := by
      have h1 : 1 * 1 * 1 ≤ 16 * l ^ 4 * (n + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.one_le_pow _ _ (by omega)))
          (Nat.one_le_pow _ _ (by omega))
      calc k = k * (1 * 1 * 1) := by ring
        _ ≤ k * (16 * l ^ 4 * (n + 1) ^ 2) := Nat.mul_le_mul_left k h1
        _ = 16 * k * l ^ 4 * (n + 1) ^ 2 := by ring
    generalize 16 * k * l ^ 4 * (n + 1) ^ 2 = D at hD4 hkD ⊢
    have e1 : 3 * d * (n + 1) = 3 * (d * n) + 3 * d := by ring
    have e2 : 2 * d * n = 2 * (d * n) := by ring
    have h23 : (2 * d - 3) * n ≤ 2 * d * n := Nat.mul_le_mul_right n (Nat.sub_le _ _)
    have hD1 : 1 ≤ D := by omega
    have hDq : D ≤ q := le_trans (Nat.le_mul_self D) (by rw [pow_two] at hD4; omega)
    have hTq : T + 5 ≤ q := by omega
    obtain ⟨hB4, hBq⟩ := L_clb_393_aux.le_sq_div hD1 hD4
    have hP : 1 ≤ q ^ (d * c) := Nat.one_le_pow _ _ (by omega)
    calc (q ^ d) ^ c + T + 3 < q ^ (d * c) * q := by
          rw [← pow_mul]; exact L_clb_393_aux.add_lt_mul hP hTq
      _ = q ^ (d * c + 1) := (pow_succ _ _).symm
      _ ≤ ((q / D) ^ 2) ^ (d * c + 1) := Nat.pow_le_pow_left hBq _
      _ = (q / D) ^ (2 * (d * c + 1)) := by rw [← pow_mul]
      _ ≤ (q / D) ^ l := Nat.pow_le_pow_right (by omega) (by linarith)
