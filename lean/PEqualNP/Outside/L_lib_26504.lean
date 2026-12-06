import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26504 : (let N : List (List ℕ) := [[1, 5, 8], [2, 5, 8], [4, 6], [1, 2, 4], [0, 7], [3, 6], [3, 7], [0, 3], [3, 6]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  refine ⟨fun i => [0, 5, 6, 7].getD (i % 4) 0, fun i => [3, 1, 8].getD (i % 3) 0, rfl, rfl, ?_, ?_⟩
  · intro i
    constructor
    · have h : (i + 1) % 4 = (i % 4 + 1) % 4 := by omega
      have hr : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
      simp only [h]
      generalize i % 4 = r at hr
      interval_cases r <;> simp [N]
    · have h : (i + 1) % 3 = (i % 3 + 1) % 3 := by omega
      have hr : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
      simp only [h]
      generalize i % 3 = r at hr
      interval_cases r <;> simp [N]
  · intro i j
    have hr : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hs : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
    simp only
    generalize i % 4 = r at hr
    generalize j % 3 = t at hs
    interval_cases r <;> interval_cases t <;> simp
