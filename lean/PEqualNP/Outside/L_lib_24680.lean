import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24680 : (∀ (n t a v : ℕ), v < n → PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.setDig n t a v) a = v) := by
  intro n t a v hv
  have hn : 0 < n := by omega
  have hp : 0 < n ^ (a - 1) := Nat.pow_pos hn
  unfold PEqualNP.UniformTemplate.setDig PEqualNP.UniformTemplate.dig
  generalize n ^ (a - 1) = p at hp
  have h1 : (t - t / p % n * p + v * p) / p = (t - t / p % n * p) / p + v := Nat.add_mul_div_right _ _ hp
  have hle : p * (t / p % n) ≤ t :=
    calc p * (t / p % n) ≤ p * (t / p) := Nat.mul_le_mul_left _ (Nat.mod_le _ _)
      _ ≤ t := Nat.mul_div_le _ _
  have h2 : (t - t / p % n * p) / p = t / p - t / p % n := by
    rw [Nat.mul_comm (t / p % n) p]
    exact Nat.sub_mul_div_of_le _ _ _ hle
  have h3 : t / p - t / p % n = n * (t / p / n) := by
    have := Nat.div_add_mod (t / p) n
    omega
  rw [h1, h2, h3, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
