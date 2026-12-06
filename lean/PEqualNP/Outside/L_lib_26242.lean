import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in

theorem PEqualNP.Outside.L_lib_26242 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 5), (0, 8), (1, 2), (1, 3), (1, 5), (1, 7), (1, 9), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 9), (4, 6), (5, 6), (6, 7), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, h⟩
  subst hE
  have key : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Fin 3,
      ¬ (a0 ≠ a3 ∧ a0 ≠ a5 ∧ a0 ≠ a8 ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a5 ∧ a1 ≠ a7 ∧ a1 ≠ a9 ∧
         a2 ≠ a4 ∧ a2 ≠ a7 ∧ a2 ≠ a8 ∧ a3 ≠ a4 ∧ a3 ≠ a5 ∧ a3 ≠ a9 ∧ a4 ≠ a6 ∧ a5 ≠ a6 ∧
         a6 ≠ a7 ∧ a8 ≠ a9) := by
    decide +kernel
  apply key (col 0) (col 1) (col 2) (col 3) (col 4) (col 5) (col 6) (col 7) (col 8) (col 9)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact h (0,3) (by simp) | exact h (0,5) (by simp) | exact h (0,8) (by simp)
    | exact h (1,2) (by simp) | exact h (1,3) (by simp) | exact h (1,5) (by simp)
    | exact h (1,7) (by simp) | exact h (1,9) (by simp) | exact h (2,4) (by simp)
    | exact h (2,7) (by simp) | exact h (2,8) (by simp) | exact h (3,4) (by simp)
    | exact h (3,5) (by simp) | exact h (3,9) (by simp) | exact h (4,6) (by simp)
    | exact h (5,6) (by simp) | exact h (6,7) (by simp) | exact h (8,9) (by simp)
