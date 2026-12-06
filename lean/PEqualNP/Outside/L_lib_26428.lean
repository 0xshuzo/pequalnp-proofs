import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26428 : (let N : List (List ℕ) := [[1, 5, 6], [2, 6], [3, 7], [4, 8], [0, 1], [1, 2], [2, 3], [3, 4], [0, 4]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  refine ⟨fun i => [0, 6, 3, 8].getD (i % 4) 0, fun i => [2, 7, 4, 1].getD (i % 4) 0, rfl, rfl, ?_, ?_⟩
  · intro i
    have h : (i + 1) % 4 = (i % 4 + 1) % 4 := by omega
    have hr : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
    simp only [h]
    generalize i % 4 = r at hr
    interval_cases r <;> simp [N]
  · intro i j
    have hr : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hs : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
    simp only
    generalize i % 4 = r at hr
    generalize j % 4 = t at hs
    interval_cases r <;> interval_cases t <;> simp
