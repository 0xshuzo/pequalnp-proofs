import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26541 : (
  let N : List (List ℕ) := [[1, 4], [2, 4], [3, 6], [0, 4], [0, 5], [1, 6], [0, 7], [3, 4]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N
  have key : ∀ r, r < 4 → (r + 1) % 4 ∈ N.getD r [] ∧ 4 + (r + 2) % 4 ∈ N.getD (4 + (r + 1) % 4) [] := by
    decide
  refine ⟨fun i => i % 4, fun i => 4 + (i + 1) % 4, rfl, rfl, ?_, ?_⟩
  · intro i
    have h1 : (i + 1) % 4 = (i % 4 + 1) % 4 := by omega
    have h2 : (i + 1 + 1) % 4 = (i % 4 + 2) % 4 := by omega
    show (i + 1) % 4 ∈ N.getD (i % 4) [] ∧ 4 + (i + 1 + 1) % 4 ∈ N.getD (4 + (i + 1) % 4) []
    rw [h1, h2]
    exact key _ (Nat.mod_lt _ (by omega))
  · intro i j
    show i % 4 ≠ 4 + (j + 1) % 4
    omega
