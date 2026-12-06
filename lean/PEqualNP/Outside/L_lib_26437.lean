import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26437_aux

def NN : List (List ℕ) := [[1, 2], [2, 3], [3, 4, 5], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [0, 10], [0, 1]]

def P (i : ℕ) : ℕ := [0, 2, 5, 7, 9].getD (i % 5) 0
def Q (i : ℕ) : ℕ := [3, 4, 6, 8, 10, 1].getD (i % 6) 0

theorem stepP (i : ℕ) : P (i + 1) ∈ NN.getD (P i) [] := by
  have h : ∀ r < 5, [0, 2, 5, 7, 9].getD ((r + 1) % 5) 0 ∈ NN.getD ([0, 2, 5, 7, 9].getD r 0) [] := by
    decide
  unfold P
  rw [Nat.add_mod]
  have := h (i % 5) (Nat.mod_lt _ (by norm_num))
  simpa using this

theorem stepQ (i : ℕ) : Q (i + 1) ∈ NN.getD (Q i) [] := by
  have h : ∀ r < 6, [3, 4, 6, 8, 10, 1].getD ((r + 1) % 6) 0 ∈ NN.getD ([3, 4, 6, 8, 10, 1].getD r 0) [] := by
    decide
  unfold Q
  rw [Nat.add_mod]
  have := h (i % 6) (Nat.mod_lt _ (by norm_num))
  simpa using this

theorem disj (i j : ℕ) : P i ≠ Q j := by
  have h : ∀ r < 5, ∀ s < 6, [0, 2, 5, 7, 9].getD r 0 ≠ [3, 4, 6, 8, 10, 1].getD s 0 := by
    decide
  exact h (i % 5) (Nat.mod_lt _ (by norm_num)) (j % 6) (Nat.mod_lt _ (by norm_num))

end PEqualNP.Outside.L_lib_26437_aux

open PEqualNP.Outside.L_lib_26437_aux in
theorem PEqualNP.Outside.L_lib_26437 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4, 5], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [0, 10], [0, 1]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact ⟨P, Q, rfl, rfl, fun i => ⟨stepP i, stepQ i⟩, disj⟩
