import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26254

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
lemma key : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Fin 3,
    ¬ (a0 ≠ a3 ∧ a0 ≠ a4 ∧ a0 ≠ a8 ∧ a1 ≠ a2 ∧ a1 ≠ a5 ∧ a1 ≠ a6 ∧ a1 ≠ a8 ∧
      a2 ≠ a5 ∧ a2 ≠ a7 ∧ a2 ≠ a8 ∧ a3 ≠ a6 ∧ a3 ≠ a9 ∧ a4 ≠ a7 ∧ a4 ≠ a9 ∧
      a5 ≠ a6 ∧ a5 ≠ a7 ∧ a6 ≠ a9 ∧ a7 ≠ a9) := by
  decide +kernel

end PEqualNP.Outside.L_lib_26254

open PEqualNP.Outside.L_lib_26254 in

theorem PEqualNP.Outside.L_lib_26254 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 4), (0, 8), (1, 2), (1, 5), (1, 6), (1, 8), (2, 5), (2, 7), (2, 8), (3, 6), (3, 9), (4, 7), (4, 9), (5, 6), (5, 7), (6, 9), (7, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, h⟩
  subst hE
  refine key (col 0) (col 1) (col 2) (col 3) (col 4) (col 5) (col 6) (col 7) (col 8) (col 9) ?_
  refine ⟨h (0,3) (by simp), h (0,4) (by simp), h (0,8) (by simp), h (1,2) (by simp),
    h (1,5) (by simp), h (1,6) (by simp), h (1,8) (by simp), h (2,5) (by simp),
    h (2,7) (by simp), h (2,8) (by simp), h (3,6) (by simp), h (3,9) (by simp),
    h (4,7) (by simp), h (4,9) (by simp), h (5,6) (by simp), h (5,7) (by simp),
    h (6,9) (by simp), h (7,9) (by simp)⟩
