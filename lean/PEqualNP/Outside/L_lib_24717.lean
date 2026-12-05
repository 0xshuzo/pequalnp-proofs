import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24717_aux

theorem eval_le (p : Polynomial ℕ) (x : ℕ) (hx : 1 ≤ x) :
    p.eval x ≤ p.eval 1 * x ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  simp only [one_pow, mul_one]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right hx
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem self_le_pow (s n : ℕ) (hn : 2 ≤ n) : s ≤ n ^ s := by
  induction s with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : 1 ≤ n ^ k := Nat.one_le_pow _ _ (by omega)
    nlinarith

theorem cube_bound (n : ℕ) (hn : 2 ≤ n) : n * n + 3 ≤ n ^ 3 := by
  have h : n ^ 3 = n * n * n := by ring
  rw [h]
  have h2 : 4 ≤ n * n := by nlinarith
  nlinarith

end PEqualNP.Outside.L_lib_24717_aux

open PEqualNP.Outside.L_lib_24717_aux in
theorem PEqualNP.Outside.L_lib_24717 : ∀ p : Polynomial ℕ, ∃ e : ℕ, ∀ n : ℕ, 2 ≤ n → p.eval (n * n) + n * n + 2 ≤ n ^ e := by
  intro p
  refine ⟨p.eval 1 + 2 * p.natDegree + 3, ?_⟩
  intro n hn
  have h1 : 1 ≤ n * n := by nlinarith
  have hA := eval_le p (n * n) h1
  have hs := self_le_pow (p.eval 1) n hn
  have hpow : (n * n) ^ p.natDegree = n ^ (2 * p.natDegree) := by
    rw [← pow_two, ← pow_mul]
  have hm : 1 ≤ n ^ (p.eval 1 + 2 * p.natDegree) := Nat.one_le_pow _ _ (by omega)
  have hA2 : p.eval (n * n) ≤ n ^ (p.eval 1 + 2 * p.natDegree) := by
    calc p.eval (n * n) ≤ p.eval 1 * (n * n) ^ p.natDegree := hA
      _ ≤ n ^ p.eval 1 * (n * n) ^ p.natDegree := Nat.mul_le_mul_right _ hs
      _ = n ^ (p.eval 1 + 2 * p.natDegree) := by rw [hpow, pow_add]
  have h3 := cube_bound n hn
  have hsplit : n ^ (p.eval 1 + 2 * p.natDegree + 3)
      = n ^ (p.eval 1 + 2 * p.natDegree) * n ^ 3 := by rw [pow_add]
  rw [hsplit]
  have hB : n * n + 2 ≤ (n * n + 2) * n ^ (p.eval 1 + 2 * p.natDegree) :=
    Nat.le_mul_of_pos_right _ hm
  calc p.eval (n * n) + n * n + 2
      ≤ n ^ (p.eval 1 + 2 * p.natDegree) + (n * n + 2) * n ^ (p.eval 1 + 2 * p.natDegree) := by
        omega
    _ = n ^ (p.eval 1 + 2 * p.natDegree) * (n * n + 3) := by ring
    _ ≤ n ^ (p.eval 1 + 2 * p.natDegree) * n ^ 3 := Nat.mul_le_mul_left _ h3
