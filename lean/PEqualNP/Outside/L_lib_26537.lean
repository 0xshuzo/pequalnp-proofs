import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26537 : let N : List (List ℕ) := [[1, 3], [2, 4], [0, 6], [4, 5], [5, 6], [1, 2, 3], [0, 5]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  refine ⟨fun i => i % 3, fun i => if i % 2 = 0 then 5 else 3, by simp, by simp, ?_, ?_⟩
  · intro i
    constructor
    · have h : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have e : (i + 1) % 3 = (i % 3 + 1) % 3 := by omega
      show (i + 1) % 3 ∈ N.getD (i % 3) []
      rw [e]
      interval_cases (i % 3) <;> decide
    · show (if (i + 1) % 2 = 0 then 5 else 3) ∈ N.getD (if i % 2 = 0 then 5 else 3) []
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · have : (i + 1) % 2 = 1 := by omega
        rw [h, this]; decide
      · have : (i + 1) % 2 = 0 := by omega
        rw [h, this]; decide
  · intro i j
    show i % 3 ≠ (if j % 2 = 0 then 5 else 3)
    have h : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
    split <;> omega
