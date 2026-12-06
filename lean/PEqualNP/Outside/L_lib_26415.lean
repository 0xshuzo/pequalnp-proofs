import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26415 :
    let N : List (List ℕ) := [[2, 4, 5], [2, 3], [3, 4], [0, 5], [1, 5], [0, 6], [1, 2]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  refine ⟨fun i => if i % 2 = 0 then 0 else 5,
    fun i => if i % 3 = 0 then 1 else if i % 3 = 1 then 2 else 4, by simp, by simp, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · rcases Nat.mod_two_eq_zero_or_one i with h | h
      · have h3 : (i + 1) % 2 = 1 := by omega
        simp [N, h, h3]
      · have h3 : (i + 1) % 2 = 0 := by omega
        simp [N, h, h3]
    · have : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases this with h | h | h
      · have h3 : (i + 1) % 3 = 1 := by omega
        simp [N, h, h3]
      · have h3 : (i + 1) % 3 = 2 := by omega
        simp [N, h, h3]
      · have h3 : (i + 1) % 3 = 0 := by omega
        simp [N, h, h3]
  · intro i j
    have hp : (if i % 2 = 0 then 0 else 5) = 0 ∨ (if i % 2 = 0 then 0 else 5) = 5 := by
      split_ifs <;> simp
    have hq : (if j % 3 = 0 then 1 else if j % 3 = 1 then 2 else 4) = 1 ∨
        (if j % 3 = 0 then 1 else if j % 3 = 1 then 2 else 4) = 2 ∨
        (if j % 3 = 0 then 1 else if j % 3 = 1 then 2 else 4) = 4 := by
      split_ifs <;> simp
    show (if i % 2 = 0 then 0 else 5) ≠ (if j % 3 = 0 then 1 else if j % 3 = 1 then 2 else 4)
    rcases hp with hp | hp <;> rcases hq with hq | hq | hq <;> rw [hp, hq] <;> decide
