import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_713

theorem logb_le (x : ℝ) (hx : 0 < x) : Real.logb 2 x ≤ 2 * x := by
  have h1 := Real.log_le_sub_one_of_pos hx
  have h2 := Real.log_two_gt_d9
  have hl : 0 < Real.log 2 := by linarith
  rw [Real.logb, div_le_iff₀ hl]
  nlinarith [mul_le_mul_of_nonneg_left (le_of_lt h2) hx.le]

theorem bN1 (k : ℕ) (hk : 2 ≤ k) : Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) ≤ 4 * k ^ 2 := by
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [Nat.ceil_le]
  push_cast
  rw [Real.logb_pow]
  have := logb_le (k : ℝ) (by linarith)
  push_cast
  nlinarith

theorem bN2 (k : ℕ) (hk : 2 ^ 20 ≤ k) :
    Nat.ceil ((241 / 100 : ℝ) * (((k * k ^ 2 : ℕ) : ℝ) * Real.logb 2 ((k - 1 : ℕ) : ℝ) +
      Real.logb 2 ((Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) + 2 : ℕ) : ℝ) + 1)) ≤ 8 * k ^ 4 := by
  have hK : (2 : ℝ) ^ 20 ≤ k := by exact_mod_cast hk
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hN1 := bN1 k (by omega)
  have hN1r : ((Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) + 2 : ℕ) : ℝ) ≤ 4 * (k : ℝ) ^ 2 + 2 := by
    have : ((Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) : ℕ) : ℝ) ≤ ((4 * k ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hN1
    push_cast at this ⊢
    linarith
  have hpos : (0 : ℝ) < ((Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) + 2 : ℕ) : ℝ) := by positivity
  have hl1 := logb_le _ hpos
  have hl2 := logb_le ((k : ℝ) - 1) (by linarith)
  rw [Nat.ceil_le, hk1]
  push_cast at hl1 hN1r ⊢
  have hk3 : (0 : ℝ) ≤ (k : ℝ) * (k : ℝ) ^ 2 := by positivity
  have h3 : (k : ℝ) * (k : ℝ) ^ 2 * Real.logb 2 ((k : ℝ) - 1) ≤ (k : ℝ) * (k : ℝ) ^ 2 * (2 * ((k : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left hl2 hk3
  nlinarith

theorem c2 (K P T a : ℝ) (hK : 2 ≤ K) (ha : a ≤ P ^ 2) (hT0 : 0 ≤ T) (hT : 8 * P ^ 2 * T ≤ K) :
    T * (a / (2 * (K - 1))) ≤ 1 / 8 := by
  have hK1 : 0 < K - 1 := by linarith
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left ha hT0]

theorem c3 (K P S F T a : ℝ) (C : ℕ) (hK : 2 ≤ K) (hP : 1 ≤ P) (hS0 : 0 ≤ S) (hS : S ≤ K ^ C)
    (hT0 : 0 ≤ T) (hT : 8 * P ^ 2 * T ≤ K) (ha0 : 0 ≤ a) (ha : a ≤ P ^ 2)
    (hF : 8 * F ^ 2 * P ^ (2 * (C + 3)) ≤ K) :
    S * F ^ 2 * T ^ 2 * (a / (2 * (K - 1))) ^ (C + 3) ≤ 1 / 8 := by
  have hK0 : 0 < K := by linarith
  have hP0 : 0 < P := by linarith
  have hq : a / (2 * (K - 1)) ≤ P ^ 2 / K := by
    rw [div_le_div_iff₀ (by linarith) hK0]
    nlinarith [mul_le_mul_of_nonneg_left ha hK0.le]
  have hq0 : 0 ≤ a / (2 * (K - 1)) := div_nonneg ha0 (by linarith)
  have hTK : T ≤ K / (8 * P ^ 2) := by rw [le_div_iff₀ (by positivity)]; linarith
  calc S * F ^ 2 * T ^ 2 * (a / (2 * (K - 1))) ^ (C + 3)
      ≤ K ^ C * F ^ 2 * (K / (8 * P ^ 2)) ^ 2 * (P ^ 2 / K) ^ (C + 3) := by gcongr
    _ = F ^ 2 * P ^ (2 * (C + 3)) / (64 * P ^ 4 * K) := by
        rw [div_pow, div_pow, ← pow_mul, pow_add K C 3]
        field_simp
        ring
    _ ≤ 1 / 8 := by
        rw [div_le_iff₀ (by positivity)]
        have hP4 : 1 ≤ P ^ 4 := one_le_pow₀ hP
        nlinarith

theorem c4 (K S F T N : ℝ) (C : ℕ) (hK : 2 ≤ K) (hS0 : 0 ≤ S) (hS : S ≤ K ^ C) (hF0 : 0 ≤ F)
    (hF : 4 * F ≤ K) (hT0 : 0 ≤ T) (hT : T ≤ K) (hN0 : 0 ≤ N) (hN : N ≤ 8 * K ^ 4) :
    2 * N * (S * F ^ 2 * T ^ 2 / (K ^ 2) ^ (C + 3 + 1)) ≤ 1 := by
  have hK0 : 0 < K := by linarith
  have hF' : F ≤ K / 4 := by linarith
  calc 2 * N * (S * F ^ 2 * T ^ 2 / (K ^ 2) ^ (C + 3 + 1))
      ≤ 2 * (8 * K ^ 4) * (K ^ C * (K / 4) ^ 2 * K ^ 2 / (K ^ 2) ^ (C + 3 + 1)) := by gcongr
    _ = 1 / K ^ C := by
        field_simp
        ring
    _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ (by linarith)

theorem c5 (K : ℝ) (hK : 2 ^ 20 ≤ K) : 8 * (K - 1) * Real.log (3 * K * (K - 1)) ≤ K ^ 2 := by
  have hK0 : 0 < K := by linarith
  set y := Real.sqrt K with hy
  have hyy : y * y = K := Real.mul_self_sqrt hK0.le
  have hy0 : 0 < y := Real.sqrt_pos.2 hK0
  have hy48 : 48 ≤ y := (Real.le_sqrt (by norm_num) hK0.le).2 (by nlinarith)
  have hlogK : Real.log K = 2 * Real.log y := by rw [hy, Real.log_sqrt hK0.le]; ring
  have hly := Real.log_le_sub_one_of_pos hy0
  have hc1 : 3 * K * (K - 1) ≤ 3 * K * K := by nlinarith
  have hc2 : 3 * K * K ≤ K * K * K :=
    mul_le_mul_of_nonneg_right (by nlinarith) hK0.le
  have h3 : Real.log (3 * K * (K - 1)) ≤ Real.log (K ^ 3) :=
    Real.log_le_log (by nlinarith) (by nlinarith)
  rw [Real.log_pow] at h3
  push_cast at h3
  have hlog3 : Real.log (3 * K * (K - 1)) ≤ 6 * y := by linarith
  have hlogpos : 0 ≤ Real.log (3 * K * (K - 1)) := Real.log_nonneg (by nlinarith)
  have : 8 * (K - 1) * Real.log (3 * K * (K - 1)) ≤ 8 * K * (6 * y) := by
    apply mul_le_mul (by linarith) hlog3 hlogpos (by linarith)
  nlinarith

theorem main :
  ∀ C Δ : ℕ, ∃ k₁ : ℕ, ∀ (k t r s : ℕ),
    k₁ ≤ k → 1 ≤ t → 8 * (C + 3) ^ 2 * 2 ^ t ≤ k → s ≤ k ^ C → r ≤ k ^ C →
    2 ≤ C + 3 ∧ C + 3 < k ∧
    (2 : ℝ) ^ t * ((((C + 3) * (C + 3 - 1) : ℕ) : ℝ) / (2 * ((k - 1 : ℕ) : ℝ))) ≤ 1 / 8 ∧
    (s : ℝ) * ((Nat.factorial (C + 3) * (C + 3 - 1) ^ (C + 3) : ℕ) : ℝ) ^ 2 * 4 ^ t *
        ((((C + 3) * (C + 3 - 1) : ℕ) : ℝ) / (2 * ((k - 1 : ℕ) : ℝ))) ^ (C + 3) ≤ 1 / 8 ∧
    2 * (Nat.ceil ((241 / 100 : ℝ) * (((k * k ^ 2 : ℕ) : ℝ) * Real.logb 2 ((k - 1 : ℕ) : ℝ) +
          Real.logb 2 ((Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) + 2 : ℕ) : ℝ) + 1)) : ℝ) *
        ((s : ℝ) * ((Nat.factorial (C + 3) * (C + 3 - 1) ^ (C + 3) : ℕ) : ℝ) ^ 2 * 4 ^ t /
          ((k ^ 2 : ℕ) : ℝ) ^ (C + 3 + 1)) ≤ 1 ∧
    8 * ((k - 1 : ℕ) : ℝ) * Real.log (3 * (k : ℝ) * ((k - 1 : ℕ) : ℝ)) ≤ ((k ^ 2 : ℕ) : ℝ) ∧
    (Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) + 2) *
      Nat.ceil ((241 / 100 : ℝ) * (((k * k ^ 2 : ℕ) : ℝ) * Real.logb 2 ((k - 1 : ℕ) : ℝ) +
        Real.logb 2 ((Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) + 2 : ℕ) : ℝ) + 1)) *
      ((C + 3).choose 2 * (r * (Nat.factorial (C + 3) * (C + 3 - 1) ^ (C + 3)) * 2 ^ t * (t + 1)) ^ Δ) ≤
      k ^ ((C + 3) * Δ + 7) := by
  intro C Δ
  let F : ℕ := Nat.factorial (C + 3) * (C + 3 - 1) ^ (C + 3)
  let Q : ℕ := (F + 1) ^ 2 * (C + 3) ^ (2 * (C + 3)) * ((C + 3).choose 2 + 1)
  refine ⟨2 ^ 20 * Q, ?_⟩
  intro k t r s hk ht hkt hs hr
  have hB1 : 1 ≤ (C + 3) ^ (2 * (C + 3)) := Nat.one_le_pow _ _ (by omega)
  have hD1 : 1 ≤ (C + 3).choose 2 + 1 := by omega
  have hA1 : 1 ≤ (F + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hF2 : F ^ 2 ≤ (F + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hQ1 : F ^ 2 * (C + 3) ^ (2 * (C + 3)) ≤ Q :=
    calc F ^ 2 * (C + 3) ^ (2 * (C + 3)) = F ^ 2 * (C + 3) ^ (2 * (C + 3)) * 1 := by ring
      _ ≤ Q := Nat.mul_le_mul (Nat.mul_le_mul_right _ hF2) hD1
  have hQ2 : F + 1 ≤ Q := by
    have h1 : F + 1 ≤ (F + 1) ^ 2 := by nlinarith
    calc F + 1 ≤ (F + 1) ^ 2 * 1 * 1 := by simpa using h1
      _ ≤ Q := Nat.mul_le_mul (Nat.mul_le_mul_left _ hB1) hD1
  have hQ3 : (C + 3).choose 2 + 1 ≤ Q :=
    calc (C + 3).choose 2 + 1 = 1 * 1 * ((C + 3).choose 2 + 1) := by ring
      _ ≤ Q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hA1 hB1)
  have hQ4 : C + 3 ≤ Q := by
    have h1 : C + 3 ≤ (C + 3) ^ (2 * (C + 3)) := Nat.le_self_pow (by omega) _
    calc C + 3 = 1 * (C + 3) * 1 := by ring
      _ ≤ Q := Nat.mul_le_mul (Nat.mul_le_mul hA1 h1) hD1
  have hk20 : 2 ^ 20 ≤ k :=
    calc 2 ^ 20 = 2 ^ 20 * 1 := by ring
      _ ≤ 2 ^ 20 * Q := Nat.mul_le_mul_left _ (by omega)
      _ ≤ k := hk
  have hk8 : 8 * (F ^ 2 * (C + 3) ^ (2 * (C + 3))) ≤ k :=
    calc 8 * (F ^ 2 * (C + 3) ^ (2 * (C + 3))) ≤ 2 ^ 20 * (F ^ 2 * (C + 3) ^ (2 * (C + 3))) :=
          Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 2 ^ 20 * Q := Nat.mul_le_mul_left _ hQ1
      _ ≤ k := hk
  have hk4F : 4 * F ≤ k :=
    calc 4 * F ≤ 2 ^ 20 * (F + 1) := by omega
      _ ≤ 2 ^ 20 * Q := Nat.mul_le_mul_left _ hQ2
      _ ≤ k := hk
  have hkC2 : 40 * (C + 3).choose 2 ≤ k :=
    calc 40 * (C + 3).choose 2 ≤ 2 ^ 20 * ((C + 3).choose 2 + 1) := by omega
      _ ≤ 2 ^ 20 * Q := Nat.mul_le_mul_left _ hQ3
      _ ≤ k := hk
  have hkp : C + 3 < k :=
    calc C + 3 < 2 ^ 20 * (C + 3) := by omega
      _ ≤ 2 ^ 20 * Q := Nat.mul_le_mul_left _ hQ4
      _ ≤ k := hk
  have h2t : 2 ^ t ≤ k := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hkt
  have ht1 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have hFk : F ≤ k := by omega
  have hK : (2 : ℝ) ^ 20 ≤ (k : ℝ) := by exact_mod_cast hk20
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hT : 8 * ((C : ℝ) + 3) ^ 2 * (2 : ℝ) ^ t ≤ (k : ℝ) := by exact_mod_cast hkt
  have ha : ((((C + 3) * (C + 3 - 1) : ℕ)) : ℝ) ≤ ((C : ℝ) + 3) ^ 2 := by
    have : (C + 3) * (C + 3 - 1) ≤ (C + 3) ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact_mod_cast this
  have h4 : (4 : ℝ) ^ t = ((2 : ℝ) ^ t) ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have hsR : (s : ℝ) ≤ (k : ℝ) ^ C := by exact_mod_cast hs
  have hN2 := bN2 k hk20
  have hN2r : ((Nat.ceil ((241 / 100 : ℝ) * (((k * k ^ 2 : ℕ) : ℝ) * Real.logb 2 ((k - 1 : ℕ) : ℝ) +
      Real.logb 2 ((Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) + 2 : ℕ) : ℝ) + 1)) : ℕ) : ℝ) ≤
      8 * (k : ℝ) ^ 4 := by exact_mod_cast hN2
  refine ⟨by omega, hkp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk1]
    exact c2 (k : ℝ) ((C : ℝ) + 3) _ _ (by linarith) ha (by positivity) hT
  · rw [hk1, h4]
    refine c3 (k : ℝ) ((C : ℝ) + 3) (s : ℝ) ((F : ℕ) : ℝ) ((2 : ℝ) ^ t) _ C (by linarith) (by linarith)
      (by positivity) hsR (by positivity) hT (by positivity) ha ?_
    have := hk8
    have h' : (8 : ℝ) * (((F : ℕ) : ℝ) ^ 2 * ((C : ℝ) + 3) ^ (2 * (C + 3))) ≤ (k : ℝ) := by exact_mod_cast this
    linarith
  · rw [h4, show (((k ^ 2 : ℕ) : ℝ)) ^ (C + 3 + 1) = ((k : ℝ) ^ 2) ^ (C + 3 + 1) by push_cast; ring]
    refine c4 (k : ℝ) (s : ℝ) ((F : ℕ) : ℝ) ((2 : ℝ) ^ t) _ C (by linarith) (by positivity) hsR (by positivity)
      ?_ (by positivity) ?_ (by positivity) hN2r
    · have : (4 : ℝ) * ((F : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4F
      exact this
    · exact_mod_cast h2t
  · rw [hk1]
    push_cast
    exact c5 _ hK
  · have hN1 := bN1 k (by omega)
    have hbase : r * (Nat.factorial (C + 3) * (C + 3 - 1) ^ (C + 3)) * 2 ^ t * (t + 1) ≤ k ^ (C + 3) :=
      calc r * (Nat.factorial (C + 3) * (C + 3 - 1) ^ (C + 3)) * 2 ^ t * (t + 1) ≤ k ^ C * k * k * k :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hr hFk) h2t) (ht1.trans h2t)
        _ = k ^ (C + 3) := by ring
    have hN1' : Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) + 2 ≤ 5 * k ^ 2 := by
      have : 4 ≤ k ^ 2 := by nlinarith
      omega
    calc _ ≤ (5 * k ^ 2) * (8 * k ^ 4) * ((C + 3).choose 2 * (k ^ (C + 3)) ^ Δ) :=
          Nat.mul_le_mul (Nat.mul_le_mul hN1' hN2) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase Δ))
      _ = 40 * (C + 3).choose 2 * (k ^ 6 * k ^ ((C + 3) * Δ)) := by ring
      _ ≤ k * (k ^ 6 * k ^ ((C + 3) * Δ)) := Nat.mul_le_mul_right _ hkC2
      _ = k ^ ((C + 3) * Δ + 7) := by ring

end PEqualNP.Outside.L_clb_713

theorem PEqualNP.Outside.L_clb_713 : (
  ∀ C Δ : ℕ, ∃ k₁ : ℕ, ∀ (k t r s : ℕ),
    k₁ ≤ k → 1 ≤ t → 8 * (C + 3) ^ 2 * 2 ^ t ≤ k → s ≤ k ^ C → r ≤ k ^ C →
    2 ≤ C + 3 ∧ C + 3 < k ∧
    (2 : ℝ) ^ t * ((((C + 3) * (C + 3 - 1) : ℕ) : ℝ) / (2 * ((k - 1 : ℕ) : ℝ))) ≤ 1 / 8 ∧
    (s : ℝ) * ((Nat.factorial (C + 3) * (C + 3 - 1) ^ (C + 3) : ℕ) : ℝ) ^ 2 * 4 ^ t *
        ((((C + 3) * (C + 3 - 1) : ℕ) : ℝ) / (2 * ((k - 1 : ℕ) : ℝ))) ^ (C + 3) ≤ 1 / 8 ∧
    2 * (Nat.ceil ((241 / 100 : ℝ) * (((k * k ^ 2 : ℕ) : ℝ) * Real.logb 2 ((k - 1 : ℕ) : ℝ) +
          Real.logb 2 ((Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) + 2 : ℕ) : ℝ) + 1)) : ℝ) *
        ((s : ℝ) * ((Nat.factorial (C + 3) * (C + 3 - 1) ^ (C + 3) : ℕ) : ℝ) ^ 2 * 4 ^ t /
          ((k ^ 2 : ℕ) : ℝ) ^ (C + 3 + 1)) ≤ 1 ∧
    8 * ((k - 1 : ℕ) : ℝ) * Real.log (3 * (k : ℝ) * ((k - 1 : ℕ) : ℝ)) ≤ ((k ^ 2 : ℕ) : ℝ) ∧
    (Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) + 2) *
      Nat.ceil ((241 / 100 : ℝ) * (((k * k ^ 2 : ℕ) : ℝ) * Real.logb 2 ((k - 1 : ℕ) : ℝ) +
        Real.logb 2 ((Nat.ceil ((k : ℝ) * Real.logb 2 ((k ^ 2 : ℕ) : ℝ)) + 2 : ℕ) : ℝ) + 1)) *
      ((C + 3).choose 2 * (r * (Nat.factorial (C + 3) * (C + 3 - 1) ^ (C + 3)) * 2 ^ t * (t + 1)) ^ Δ) ≤
      k ^ ((C + 3) * Δ + 7)
  ) := by
  exact PEqualNP.Outside.L_clb_713.main
