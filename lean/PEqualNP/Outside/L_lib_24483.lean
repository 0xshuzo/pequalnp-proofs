import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24483 :
  ∀ (p : ℝ), 0 < p → p < 1 → ∀ (n y : ℕ), 1 ≤ y →
    (n : ℝ) ^ y * (Real.sqrt p) ^ n ≤ (2 * (y : ℝ) / (Real.exp 1 * Real.log (1 / p))) ^ y := by
  intro p hp0 hp1 n y hy
  have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hL : 0 < Real.log (1 / p) := Real.log_pos ((one_lt_div hp0).2 hp1)
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log (1 / p) := ⟨_, rfl⟩
  rw [← hLdef] at hL ⊢
  have hlogp : Real.log p = -L := by
    rw [hLdef, one_div, Real.log_inv, neg_neg]
  have hsq : Real.sqrt p = Real.exp (-L / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp0, hlogp]
    congr 1
    ring
  have hpow : (Real.sqrt p) ^ n = Real.exp (-((n : ℝ) * L) / 2) := by
    rw [hsq, ← Real.exp_nat_mul]
    congr 1
    ring
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (n : ℝ) * L / (2 * (y : ℝ)) := ⟨_, rfl⟩
  have hn : (n : ℝ) * L = 2 * (y : ℝ) * u := by
    rw [hu]
    field_simp
  have hexp : Real.exp (-1) * Real.exp u = Real.exp (u - 1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 : u ≤ Real.exp u * Real.exp (-1) := by
    have := Real.add_one_le_exp (u - 1)
    rw [mul_comm, hexp]
    linarith
  have h2 : u * Real.exp (-u) ≤ Real.exp (-1) := by
    have hpos : 0 < Real.exp (-u) := Real.exp_pos _
    have : Real.exp u * Real.exp (-1) * Real.exp (-u) = Real.exp (-1) := by
      rw [mul_comm (Real.exp u), mul_assoc, ← Real.exp_add]
      simp
    calc u * Real.exp (-u) ≤ Real.exp u * Real.exp (-1) * Real.exp (-u) := mul_le_mul_of_nonneg_right h1 hpos.le
      _ = Real.exp (-1) := this
  have hA : (n : ℝ) * Real.exp (-u) ≤ 2 * (y : ℝ) / (Real.exp 1 * L) := by
    have hn' : (n : ℝ) = 2 * (y : ℝ) * u / L := by
      field_simp
      linarith
    have he : Real.exp (-1) = 1 / Real.exp 1 := by
      rw [Real.exp_neg, one_div]
    have hepos : 0 < Real.exp 1 := Real.exp_pos 1
    have step : (n : ℝ) * Real.exp (-u) = (2 * (y : ℝ) / L) * (u * Real.exp (-u)) := by
      rw [hn']
      ring
    rw [step]
    have hc : 0 ≤ 2 * (y : ℝ) / L := by positivity
    calc (2 * (y : ℝ) / L) * (u * Real.exp (-u)) ≤ (2 * (y : ℝ) / L) * Real.exp (-1) := mul_le_mul_of_nonneg_left h2 hc
      _ = 2 * (y : ℝ) / (Real.exp 1 * L) := by
        rw [he]
        field_simp
  have hAn : (0 : ℝ) ≤ (n : ℝ) * Real.exp (-u) := by positivity
  have hrew : (n : ℝ) ^ y * (Real.sqrt p) ^ n = ((n : ℝ) * Real.exp (-u)) ^ y := by
    rw [hpow, mul_pow, ← Real.exp_nat_mul]
    congr 2
    rw [hu]
    field_simp
  rw [hrew]
  exact pow_le_pow_left₀ hAn hA y
