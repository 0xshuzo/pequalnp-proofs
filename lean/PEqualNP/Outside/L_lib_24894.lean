import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24894 : (∀ n t : ℕ, 1 ≤ n → t < n ^ 2 →
  (n - 1 - PEqualNP.UniformTemplate.dig n t 2) * n + (n - 1 - PEqualNP.UniformTemplate.dig n t 1) = n ^ 2 - 1 - t) := by
  intro n t hn ht
  have hq : t / n < n := (Nat.div_lt_iff_lt_mul (by omega : 0 < n)).2 (by simpa [pow_two] using ht)
  have hr := Nat.mod_lt t (by omega : 0 < n)
  have hd := Nat.mod_add_div t n
  rw [Nat.mul_comm n (t / n)] at hd
  have hmul := Nat.mul_le_mul_right n (show t / n ≤ n - 1 by omega)
  simp only [PEqualNP.UniformTemplate.dig, Nat.reduceSub, pow_one, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hq]
  rw [Nat.sub_mul, Nat.sub_mul, one_mul] at *
  rw [pow_two] at ht ⊢
  have hnn : n ≤ n * n := by simpa using Nat.mul_le_mul_right n hn
  generalize t % n = r at *
  generalize t / n = q at *
  generalize q * n = p at *
  generalize n * n = u at *
  omega
