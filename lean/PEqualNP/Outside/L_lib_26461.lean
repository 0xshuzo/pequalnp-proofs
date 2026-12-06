import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26461 : (let N : List (List ℕ) := [[1, 3], [2, 6], [0, 1], [1, 4], [2, 5], [1, 2], [2, 5, 7], [0, 2]]
∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  refine ⟨(fun i => ([3, 4, 2, 0] : List ℕ).getD (i % 4) 0),
    (fun i => ([6, 5, 1] : List ℕ).getD (i % 3) 0),
    by decide, by decide, ?_, ?_⟩
  · intro i
    constructor
    · have hi : i % 4 < 4 := Nat.mod_lt i (by decide)
      interval_cases h : i % 4 <;>
        norm_num [Nat.add_mod, h, List.getD]
    · have hi : i % 3 < 3 := Nat.mod_lt i (by decide)
      interval_cases h : i % 3 <;>
        norm_num [Nat.add_mod, h, List.getD]
  · intro i j
    have hi : i % 4 < 4 := Nat.mod_lt i (by decide)
    have hj : j % 3 < 3 := Nat.mod_lt j (by decide)
    interval_cases h : i % 4 <;> interval_cases k : j % 3 <;>
      norm_num [h, k, List.getD]
