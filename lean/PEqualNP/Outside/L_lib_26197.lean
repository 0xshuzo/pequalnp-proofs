import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26197 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 1), (0, 2), (0, 5), (1, 3), (1, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ c : Fin 7 → Fin 3, ¬ (c 0 ≠ c 1 ∧ c 0 ≠ c 2 ∧ c 0 ≠ c 5 ∧ c 1 ≠ c 3 ∧ c 1 ≠ c 4 ∧ c 2 ≠ c 5 ∧ c 2 ≠ c 6 ∧ c 3 ≠ c 4 ∧ c 3 ≠ c 6 ∧ c 4 ≠ c 6 ∧ c 5 ≠ c 6) := by decide +kernel
  apply key (fun i => col i.val)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h (0, 1) (by simp)
  · exact h (0, 2) (by simp)
  · exact h (0, 5) (by simp)
  · exact h (1, 3) (by simp)
  · exact h (1, 4) (by simp)
  · exact h (2, 5) (by simp)
  · exact h (2, 6) (by simp)
  · exact h (3, 4) (by simp)
  · exact h (3, 6) (by simp)
  · exact h (4, 6) (by simp)
  · exact h (5, 6) (by simp)
