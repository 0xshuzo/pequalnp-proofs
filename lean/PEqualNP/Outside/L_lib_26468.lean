import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26468 : (
  let N : List (List ℕ) := [[2, 6, 7], [2, 3, 4, 5], [3, 6, 7], [4, 7, 8], [5, 8, 9], [0, 9], [1, 7], [1, 8], [1, 9], [0, 1]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  refine ⟨fun i => [0, 7, 8, 9].getD (i % 4) 0, fun i => [1, 2, 6].getD (i % 3) 0, rfl, rfl, ?_, ?_⟩
  · intro i
    dsimp only
    rw [show (i + 1) % 4 = (i % 4 + 1) % 4 by omega, show (i + 1) % 3 = (i % 3 + 1) % 3 by omega]
    have h4 : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have h3 : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
    generalize i % 4 = a at *
    generalize i % 3 = b at *
    interval_cases a <;> interval_cases b <;> decide
  · intro i j
    dsimp only
    have h4 : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have h3 : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
    generalize i % 4 = a at *
    generalize j % 3 = b at *
    interval_cases a <;> interval_cases b <;> decide
