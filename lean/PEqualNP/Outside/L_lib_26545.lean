import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26545 : (let N : List (List ℕ) := [[1, 2, 3], [2, 3, 4], [3, 4, 5], [4, 5, 6], [5, 6, 7], [0, 6, 7], [0, 1, 7], [0, 1, 2]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  refine ⟨fun i => [0, 2, 5].getD (i % 3) 0, fun i => [4, 6, 1].getD (i % 3) 0, rfl, rfl, ?_, ?_⟩
  · intro i
    constructor
    · have h : (i + 1) % 3 = (i % 3 + 1) % 3 := by omega
      have hr : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
      simp only [h]
      generalize i % 3 = r at hr
      interval_cases r <;> simp [N]
    · have h : (i + 1) % 3 = (i % 3 + 1) % 3 := by omega
      have hr : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
      simp only [h]
      generalize i % 3 = r at hr
      interval_cases r <;> simp [N]
  · intro i j
    have hr : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hs : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
    simp only
    generalize i % 3 = r at hr
    generalize j % 3 = t at hs
    interval_cases r <;> interval_cases t <;> simp
