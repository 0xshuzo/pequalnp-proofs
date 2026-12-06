import Mathlib.Tactic
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26435 : let N : List (List ℕ) := [[1, 6, 7], [2, 6], [4, 7], [1, 2], [5, 8], [0, 9], [3, 7], [3, 8], [3, 9], [0, 3]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  refine ⟨fun i => [0, 7, 8, 9].getD (i % 4) 0, fun i => [3, 1, 6].getD (i % 3) 0,
    by decide, by decide, ?_, ?_⟩
  · intro i
    have h4 : (i + 1) % 4 = (i % 4 + 1) % 4 := by omega
    have h3 : (i + 1) % 3 = (i % 3 + 1) % 3 := by omega
    simp only [h4, h3]
    have a : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have b : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
    generalize i % 4 = k at a ⊢
    generalize i % 3 = m at b ⊢
    interval_cases k <;> interval_cases m <;> decide
  · intro i j
    have a : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have b : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
    simp only
    generalize i % 4 = k at a ⊢
    generalize j % 3 = m at b ⊢
    interval_cases k <;> interval_cases m <;> decide
