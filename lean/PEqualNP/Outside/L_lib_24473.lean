import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24473 : (∀ (a v j : ℕ), a ≤ v → ((a.choose j : ℚ) / (v.choose j : ℚ)) ≤ ((a : ℚ) / v) ^ j) := by
  intro a v j hav
  have key : ∀ j : ℕ, a.choose j * v ^ j ≤ v.choose j * a ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ k ih =>
      have hfac : (a - k) * v ≤ (v - k) * a := by
        rcases le_or_gt k a with hk | hk
        · have h1 : (a - k) * v + k * v = a * v := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hk]
          have h2 : (v - k) * a + k * a = v * a := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (hk.trans hav)]
          have h3 : k * a ≤ k * v := Nat.mul_le_mul_left k hav
          rw [Nat.mul_comm v a] at h2
          omega
        · rw [Nat.sub_eq_zero_of_le hk.le]; simp
      have hA := Nat.choose_succ_right_eq a k
      have hV := Nat.choose_succ_right_eq v k
      have hprod : (a.choose k * v ^ k) * ((a - k) * v) ≤ (v.choose k * a ^ k) * ((v - k) * a) :=
        Nat.mul_le_mul ih hfac
      have hpos : 0 < k + 1 := Nat.succ_pos k
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc a.choose (k + 1) * v ^ (k + 1) * (k + 1)
          = (a.choose (k + 1) * (k + 1)) * v ^ (k + 1) := by ring
        _ = (a.choose k * (a - k)) * v ^ (k + 1) := by rw [hA]
        _ = (a.choose k * v ^ k) * ((a - k) * v) := by ring
        _ ≤ (v.choose k * a ^ k) * ((v - k) * a) := hprod
        _ = (v.choose k * (v - k)) * a ^ (k + 1) := by ring
        _ = (v.choose (k + 1) * (k + 1)) * a ^ (k + 1) := by rw [hV]
        _ = v.choose (k + 1) * a ^ (k + 1) * (k + 1) := by ring
  have hk := key j
  rcases Nat.eq_zero_or_pos (v.choose j) with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, div_zero]
    positivity
  rcases Nat.eq_zero_or_pos v with hv0 | hv
  · subst hv0
    have ha0 : a = 0 := by omega
    subst ha0
    have hj : j = 0 := by
      by_contra hne
      rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hne)] at hpos
      exact lt_irrefl 0 hpos
    subst hj; simp
  rw [div_pow, div_le_div_iff₀ (by exact_mod_cast hpos) (by positivity)]
  have : ((a.choose j * v ^ j : ℕ) : ℚ) ≤ ((v.choose j * a ^ j : ℕ) : ℚ) := by exact_mod_cast hk
  push_cast at this
  linarith [this, mul_comm ((a : ℚ) ^ j) (v.choose j : ℚ)]
