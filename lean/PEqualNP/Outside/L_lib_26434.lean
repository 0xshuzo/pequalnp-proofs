import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26434 : let N : List (List ℕ) := [[1, 3], [2, 7], [0, 1], [1, 4], [2, 5], [1, 6], [1, 2], [2, 6, 8], [0, 9], [0, 2]]
∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  refine ⟨fun i => [3, 4, 2, 0].getD (i % 4) 0, fun i => [7, 6, 1].getD (i % 3) 0,
    rfl, rfl, ?_, ?_⟩
  · intro i
    have h1 : (i + 1) % 4 = (i % 4 + 1) % 4 := by omega
    have h2 : (i + 1) % 3 = (i % 3 + 1) % 3 := by omega
    have ha : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hb : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
    simp only [h1, h2]
    generalize i % 4 = a at *
    generalize i % 3 = b at *
    interval_cases a <;> interval_cases b <;> decide
  · intro i j
    have ha : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hb : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
    simp only
    generalize i % 4 = a at *
    generalize j % 3 = b at *
    interval_cases a <;> interval_cases b <;> decide
