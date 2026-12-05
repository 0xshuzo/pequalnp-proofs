import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_367 : (∀ k : ℕ, (1 ≤ (k - 6).choose 2 ↔ 8 ≤ k)) := by
  intro k
  constructor
  · intro h
    by_contra hk
    have hlt : k - 6 < 2 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt] at h
    omega
  · intro hk
    exact Nat.choose_pos (by omega)
