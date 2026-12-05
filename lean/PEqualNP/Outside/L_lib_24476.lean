import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24476 : (
  ∀ (n x : ℕ) (p θ : ℝ), 0 < p → p < 1 → 0 ≤ θ → 1 ≤ x →
    (2 / (Real.sqrt p * Real.log (1 / p))) * θ ≤ 1 / 2 →
    ∑ y ∈ Finset.Icc x n, (n.choose y : ℝ) * θ ^ y * p ^ (((n : ℝ) - y) / 2) ≤
      2 * ((2 / (Real.sqrt p * Real.log (1 / p))) * θ) ^ x
  ) := by
  intro n x p θ hp hp1 hθ _hx hκ
  set L := Real.log (1 / p) with hLdef
  have hL : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hp]; linarith)
  have hLa : L = - Real.log p := by rw [hLdef, one_div, Real.log_inv]
  have hsq : Real.sqrt p = Real.exp (Real.log p / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp]; ring_nf
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  set κ := 2 / (Real.sqrt p * L) with hκdef
  have hκpos : 0 < κ := by positivity
  set r := κ * θ with hrdef
  have hr0 : 0 ≤ r := by positivity

  have hterm : ∀ y ∈ Finset.Icc x n,
      (n.choose y : ℝ) * θ ^ y * p ^ (((n : ℝ) - y) / 2) ≤ r ^ y := by
    intro y _
    have key : (n.choose y : ℝ) * p ^ (((n : ℝ) - y) / 2) ≤ κ ^ y := by
      have h1 : (n.choose y : ℝ) * (L / 2) ^ y ≤ Real.exp (n * L / 2) := by
        calc (n.choose y : ℝ) * (L / 2) ^ y ≤ ((n : ℝ) ^ y / (y.factorial : ℝ)) * (L / 2) ^ y := by
              gcongr; exact Nat.choose_le_pow_div y n
          _ = ((n : ℝ) * L / 2) ^ y / (y.factorial : ℝ) := by rw [mul_div_assoc, mul_pow]; ring
          _ ≤ Real.exp (n * L / 2) := Real.pow_div_factorial_le_exp _ (by positivity) y
      have hpw : p ^ (((n : ℝ) - y) / 2) = Real.exp (- (n * L / 2)) * Real.exp (y * L / 2) := by
        rw [Real.rpow_def_of_pos hp, ← Real.exp_add, hLa]; congr 1; ring
      have hκy : κ ^ y = 2 ^ y / (Real.exp (- (y * L / 2)) * L ^ y) := by
        rw [hκdef, div_pow, mul_pow, hsq, ← Real.exp_nat_mul, hLa]; congr 2; ring_nf
      rw [hpw, hκy, le_div_iff₀ (by positivity)]
      have e1 : Real.exp (- (n * L / 2)) * Real.exp (n * L / 2) = 1 := by
        rw [← Real.exp_add]; simp
      have e2 : Real.exp (y * L / 2) * Real.exp (- (y * L / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      have hE : 0 < Real.exp (- (n * L / 2)) := Real.exp_pos _
      calc (n.choose y : ℝ) * (Real.exp (- (n * L / 2)) * Real.exp (y * L / 2)) *
            (Real.exp (- (y * L / 2)) * L ^ y)
          = 2 ^ y * Real.exp (- (n * L / 2)) * ((n.choose y : ℝ) * (L / 2) ^ y) := by
            calc (n.choose y : ℝ) * (Real.exp (- (n * L / 2)) * Real.exp (y * L / 2)) *
                  (Real.exp (- (y * L / 2)) * L ^ y)
                = (n.choose y : ℝ) * Real.exp (- (n * L / 2)) * L ^ y *
                    (Real.exp (y * L / 2) * Real.exp (- (y * L / 2))) := by ring
              _ = (n.choose y : ℝ) * Real.exp (- (n * L / 2)) * L ^ y := by rw [e2, mul_one]
              _ = 2 ^ y * Real.exp (- (n * L / 2)) * ((n.choose y : ℝ) * (L / 2) ^ y) := by
                rw [div_pow]; field_simp
        _ ≤ 2 ^ y * Real.exp (- (n * L / 2)) * Real.exp (n * L / 2) := by gcongr
        _ = 2 ^ y := by rw [mul_assoc, e1, mul_one]
    calc (n.choose y : ℝ) * θ ^ y * p ^ (((n : ℝ) - y) / 2)
        = θ ^ y * ((n.choose y : ℝ) * p ^ (((n : ℝ) - y) / 2)) := by ring
      _ ≤ θ ^ y * κ ^ y := by gcongr
      _ = r ^ y := by rw [hrdef, mul_pow, mul_comm]
  calc ∑ y ∈ Finset.Icc x n, (n.choose y : ℝ) * θ ^ y * p ^ (((n : ℝ) - y) / 2)
      ≤ ∑ y ∈ Finset.Icc x n, r ^ y := Finset.sum_le_sum hterm
    _ = ∑ y ∈ Finset.Ico x (n + 1), r ^ y := by
        congr 1
    _ ≤ r ^ x / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 (by linarith)
    _ ≤ 2 * r ^ x := by
        rw [div_le_iff₀ (by linarith)]
        have : 0 ≤ r ^ x := pow_nonneg hr0 x
        nlinarith
