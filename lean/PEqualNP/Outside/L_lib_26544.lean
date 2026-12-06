import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26544 : (
  let N : List (List ℕ) := [[1, 4], [2, 4], [3, 6], [0, 4], [0, 5], [1, 6], [3, 7], [3, 4]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N
  refine ⟨fun i => i % 4, fun i => (i % 4 + 2) % 4 + 4, rfl, rfl, ?_, ?_⟩
  · intro i
    have h : i % 4 < 4 := Nat.mod_lt i (by norm_num)
    have e : (i + 1) % 4 = (i % 4 + 1) % 4 := by omega
    simp only [e]
    interval_cases (i % 4) <;> decide
  · intro i j
    show i % 4 ≠ (j % 4 + 2) % 4 + 4
    have h : i % 4 < 4 := Nat.mod_lt i (by norm_num)
    omega
