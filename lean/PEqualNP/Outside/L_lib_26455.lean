
import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26455 : let N : List (List ℕ) := [[2, 4, 5], [2, 3], [4, 5, 6], [0, 5], [1, 5], [0, 1], [3, 5]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  refine ⟨fun i => if i % 2 = 0 then 0 else 5,
    fun i => if i % 3 = 0 then 1 else if i % 3 = 1 then 2 else 4, by simp, by simp, ?_, ?_⟩
  · intro i
    have h2 : i % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have h3 : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have e2 : (i + 1) % 2 = (i % 2 + 1) % 2 := by omega
    have e3 : (i + 1) % 3 = (i % 3 + 1) % 3 := by omega
    simp only [e2, e3]
    interval_cases (i % 2) <;> interval_cases (i % 3) <;> decide
  · intro i j
    simp only []
    split_ifs <;> decide
