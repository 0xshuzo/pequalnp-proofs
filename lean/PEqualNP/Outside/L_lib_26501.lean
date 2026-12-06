import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26501 : (let N : List (List ℕ) := [[1, 5], [3, 5], [1, 3, 4, 8], [4, 6, 8], [0, 7], [2, 6], [2, 7], [0, 2], [0, 7]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  let p : ℕ → ℕ := fun i => if i % 4 = 0 then 0 else if i % 4 = 1 then 1 else if i % 4 = 2 then 3 else 4
  let q : ℕ → ℕ := fun i => if i % 3 = 0 then 2 else if i % 3 = 1 then 8 else 7
  refine ⟨p, q, by decide, by decide, ?_, ?_⟩
  · intro i
    have hp : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by
      have hh := Nat.mod_lt i (by decide : 0 < 4)
      omega
    have hq : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by
      have hh := Nat.mod_lt i (by decide : 0 < 3)
      omega
    constructor
    · rcases hp with h | h | h | h <;> simp [p, Nat.add_mod, h]
    · rcases hq with h | h | h <;> simp [q, Nat.add_mod, h]
  · intro i j
    dsimp [p, q]
    split_ifs <;> simp_all
