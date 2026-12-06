import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26495 : (let N : List (List ℕ) := [[2, 3, 5], [0, 5], [4, 5], [2, 4, 5], [1, 5], [1, 2, 3, 4]]
∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  refine ⟨(fun i => if i % 4 = 0 then 1 else if i % 4 = 1 then 0 else if i % 4 = 2 then 3 else 4),
    (fun i => if i % 2 = 0 then 2 else 5), rfl, rfl, ?_, ?_⟩
  · intro i
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by decide)
    have hi2 : i % 2 < 2 := Nat.mod_lt i (by decide)
    interval_cases h4 : i % 4 <;>
      interval_cases h2 : i % 2 <;>
        norm_num [Nat.add_mod, h4, h2]
  · intro i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by decide)
    have hj2 : j % 2 < 2 := Nat.mod_lt j (by decide)
    interval_cases h4 : i % 4 <;>
      interval_cases h2 : j % 2 <;>
        norm_num [h4, h2]
