import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26513 : (let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [0, 11], [0, 1]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  have advance (v : Fin 12) : (v.val + 2) % 12 ∈ N.getD v.val [] := by
    fin_cases v <;> decide
  let walk (start i : ℕ) := (start + 2 * i) % 12
  have step (start i : ℕ) : walk start (i + 1) ∈ N.getD (walk start i) [] := by
    have hv : walk start i < 12 := Nat.mod_lt _ (by decide)
    have hs : walk start (i + 1) = (walk start i + 2) % 12 := by
      simp [walk, Nat.mul_succ, Nat.mod_add_mod, Nat.add_assoc]
    rw [hs]
    exact advance ⟨walk start i, hv⟩
  refine ⟨walk 0, walk 5, rfl, rfl, fun i => ⟨step 0 i, step 5 i⟩, ?_⟩
  intro i j
  dsimp [walk]
  omega
