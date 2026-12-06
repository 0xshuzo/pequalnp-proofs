import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26449 : (let N : List (List ℕ) := [[1, 7, 8], [2, 7], [4, 8], [1, 2], [5, 9], [6, 10], [0, 11], [3, 8], [3, 9], [3, 10], [3, 11], [0, 3]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  refine ⟨fun i => [0, 8, 9, 10, 11].getD (i % 5) 0, fun i => [3, 1, 7].getD (i % 3) 0, rfl, rfl, ?_, ?_⟩
  · intro i
    constructor
    · have h : (i + 1) % 5 = (i % 5 + 1) % 5 := by omega
      have hr : i % 5 < 5 := Nat.mod_lt _ (by norm_num)
      simp only [h]
      generalize i % 5 = r at hr
      interval_cases r <;> simp [N]
    · have h : (i + 1) % 3 = (i % 3 + 1) % 3 := by omega
      have hr : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
      simp only [h]
      generalize i % 3 = r at hr
      interval_cases r <;> simp [N]
  · intro i j
    have hr : i % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have hs : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
    simp only
    generalize i % 5 = r at hr
    generalize j % 3 = t at hs
    interval_cases r <;> interval_cases t <;> simp
