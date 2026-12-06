import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26355
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
lemma key : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Fin 3,
    ¬ (a0 ≠ a1 ∧ a0 ≠ a5 ∧ a0 ≠ a7 ∧ a1 ≠ a3 ∧ a1 ≠ a7 ∧ a1 ≠ a8 ∧ a2 ≠ a4 ∧ a2 ≠ a6 ∧
    a2 ≠ a7 ∧ a3 ≠ a6 ∧ a3 ≠ a7 ∧ a4 ≠ a5 ∧ a4 ≠ a9 ∧ a5 ≠ a6 ∧ a5 ≠ a8 ∧ a6 ≠ a7 ∧
    a7 ≠ a9 ∧ a8 ≠ a9) := by
  decide +kernel
end PEqualNP.Outside.L_lib_26355

theorem PEqualNP.Outside.L_lib_26355 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 5), (0, 7), (1, 3), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (3, 6), (3, 7), (4, 5), (4, 9), (5, 6), (5, 8), (6, 7), (7, 9), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, h⟩
  subst hE
  have h01 := h (0,1) (by simp)
  have h05 := h (0,5) (by simp)
  have h07 := h (0,7) (by simp)
  have h13 := h (1,3) (by simp)
  have h17 := h (1,7) (by simp)
  have h18 := h (1,8) (by simp)
  have h24 := h (2,4) (by simp)
  have h26 := h (2,6) (by simp)
  have h27 := h (2,7) (by simp)
  have h36 := h (3,6) (by simp)
  have h37 := h (3,7) (by simp)
  have h45 := h (4,5) (by simp)
  have h49 := h (4,9) (by simp)
  have h56 := h (5,6) (by simp)
  have h58 := h (5,8) (by simp)
  have h67 := h (6,7) (by simp)
  have h79 := h (7,9) (by simp)
  have h89 := h (8,9) (by simp)
  exact PEqualNP.Outside.L_lib_26355.key _ _ _ _ _ _ _ _ _ _ ⟨h01, h05, h07, h13, h17, h18, h24, h26, h27, h36, h37, h45, h49, h56, h58, h67, h79, h89⟩
