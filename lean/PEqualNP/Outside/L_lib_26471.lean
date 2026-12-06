import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26471 : let N : List (List ℕ) := [[2, 6], [0, 6, 7], [4, 7], [0, 4], [5, 8], [1, 9], [3, 7], [3, 8], [3, 9], [1, 3]]
∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  refine ⟨fun i => [1, 7, 8, 9].getD (i % 4) 0, fun i => [3, 0, 6].getD (i % 3) 0,
    rfl, rfl, ?_, ?_⟩
  · intro i
    constructor
    · have ha : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
      beta_reduce
      rw [Nat.add_mod]
      generalize i % 4 = a at *
      interval_cases a <;> decide
    · have hb : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
      beta_reduce
      rw [Nat.add_mod]
      generalize i % 3 = b at *
      interval_cases b <;> decide
  · intro i j
    have ha : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hb : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
    show [1, 7, 8, 9].getD (i % 4) 0 ≠ [3, 0, 6].getD (j % 3) 0
    generalize i % 4 = a at *
    generalize j % 3 = b at *
    interval_cases a <;> interval_cases b <;> decide
