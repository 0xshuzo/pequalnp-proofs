import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26502 : (
  let N : List (List ℕ) := [[2, 6], [2, 3, 4, 5, 10], [3, 6], [4, 7], [5, 8, 10], [0, 9], [1, 7], [1, 8], [1, 9], [0, 1], [0, 9]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  refine ⟨fun i => [0, 2, 3, 4, 5].getD (i % 5) 0, fun i => [1, 10, 9].getD (i % 3) 0,
    by decide, by decide, ?_, ?_⟩
  · intro i
    have h5 : i % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have h3 : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have e5 : (i + 1) % 5 = (i % 5 + 1) % 5 := by omega
    have e3 : (i + 1) % 3 = (i % 3 + 1) % 3 := by omega
    dsimp only
    rw [e5, e3]
    generalize i % 5 = a at h5 ⊢
    generalize i % 3 = b at h3 ⊢
    interval_cases a <;> interval_cases b <;> decide
  · intro i j
    have h5 : i % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have h3 : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
    dsimp only
    generalize i % 5 = a at h5 ⊢
    generalize j % 3 = b at h3 ⊢
    interval_cases a <;> interval_cases b <;> decide
