import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25548 : (∀ n k : ℕ, 3 * k ≤ n → Nat.choose n k ^ 3 * 4 ^ n ≤ 27 ^ n) := by
  intro n k hkn
  have hknle : k ≤ n := by omega
  have hbin : 3 ^ n = ∑ i ∈ Finset.range (n + 1), 2 ^ (n - i) * Nat.choose n i := by
    rw [show (3 : ℕ) = 1 + 2 by norm_num, add_pow]
    simp
  have hkMem : k ∈ Finset.range (n + 1) := by
    exact Finset.mem_range.mpr (by omega)
  have hterm' : 2 ^ (n - k) * Nat.choose n k ≤
      ∑ i ∈ Finset.range (n + 1), 2 ^ (n - i) * Nat.choose n i := by
    exact Finset.single_le_sum (fun i hi => Nat.zero_le (2 ^ (n - i) * Nat.choose n i)) hkMem
  have hterm : Nat.choose n k * 2 ^ (n - k) ≤ 3 ^ n := by
    calc
      Nat.choose n k * 2 ^ (n - k) = 2 ^ (n - k) * Nat.choose n k := by rw [Nat.mul_comm]
      _ ≤ ∑ i ∈ Finset.range (n + 1), 2 ^ (n - i) * Nat.choose n i := hterm'
      _ = 3 ^ n := hbin.symm
  have hcube : Nat.choose n k ^ 3 * 8 ^ (n - k) ≤ 27 ^ n := by
    have hpow : (Nat.choose n k * 2 ^ (n - k)) ^ 3 ≤ (3 ^ n) ^ 3 := by
      gcongr
    have hpowEq : (2 ^ (n - k)) ^ 3 = 8 ^ (n - k) := by
      calc
        (2 ^ (n - k)) ^ 3 = 2 ^ ((n - k) * 3) := by rw [← pow_mul]
        _ = 2 ^ (3 * (n - k)) := by rw [Nat.mul_comm]
        _ = 8 ^ (n - k) := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
    calc
      Nat.choose n k ^ 3 * 8 ^ (n - k) = (Nat.choose n k * 2 ^ (n - k)) ^ 3 := by
        rw [mul_pow, hpowEq]
      _ ≤ (3 ^ n) ^ 3 := hpow
      _ = 27 ^ n := by
        rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ← pow_mul, ← pow_mul]
        congr 1
        omega
  have hexp : 2 * n ≤ 3 * (n - k) := by omega
  have h4 : 4 ^ n ≤ 8 ^ (n - k) := by
    calc
      4 ^ n = 2 ^ (2 * n) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ ≤ 2 ^ (3 * (n - k)) := by gcongr
      _ = 8 ^ (n - k) := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
  calc
    Nat.choose n k ^ 3 * 4 ^ n ≤ Nat.choose n k ^ 3 * 8 ^ (n - k) := by
      exact Nat.mul_le_mul_left _ h4
    _ ≤ 27 ^ n := hcube
