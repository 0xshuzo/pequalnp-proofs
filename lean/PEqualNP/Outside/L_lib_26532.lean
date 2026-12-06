import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26532 : let N : List (List ℕ) := [[1, 6], [3, 6], [1, 3, 4, 5], [4, 7], [2, 5], [0, 2], [2, 7], [0, 2]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  refine ⟨fun i => [0, 1, 3, 7].getD (i % 4) 0, fun i => [2, 4].getD (i % 2) 0,
    by decide, by decide, ?_, ?_⟩
  · intro i
    have h4 : (i + 1) % 4 = (i % 4 + 1) % 4 := by omega
    have h2 : (i + 1) % 2 = (i % 2 + 1) % 2 := by omega
    simp only [h4, h2]
    have a : i % 4 < 4 := Nat.mod_lt _ (by omega)
    have b : i % 2 < 2 := Nat.mod_lt _ (by omega)
    generalize i % 4 = x at a ⊢
    generalize i % 2 = y at b ⊢
    interval_cases x <;> interval_cases y <;> decide
  · intro i j
    dsimp only
    have a : i % 4 < 4 := Nat.mod_lt _ (by omega)
    have b : j % 2 < 2 := Nat.mod_lt _ (by omega)
    generalize i % 4 = x at a ⊢
    generalize j % 2 = y at b ⊢
    interval_cases x <;> interval_cases y <;> decide
