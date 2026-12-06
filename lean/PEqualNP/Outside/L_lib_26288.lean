import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26288_aux

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
theorem key : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Fin 3,
    a0 = a1 ∨ a0 = a4 ∨ a0 = a5 ∨ a1 = a4 ∨ a1 = a5 ∨ a2 = a3 ∨ a2 = a4 ∨ a2 = a6 ∨ a2 = a8 ∨ a3 = a5 ∨ a3 = a7 ∨ a3 = a8 ∨ a4 = a6 ∨ a5 = a7 ∨ a6 = a9 ∨ a7 = a9 ∨ a8 = a9 := by
  decide +kernel

end PEqualNP.Outside.L_lib_26288_aux

theorem PEqualNP.Outside.L_lib_26288 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (2, 4), (2, 6), (2, 8), (3, 5), (3, 7), (3, 8), (4, 6), (5, 7), (6, 9), (7, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨col, h⟩
  have h0 : col 0 ≠ col 1 := h (0, 1) (by simp)
  have h1 : col 0 ≠ col 4 := h (0, 4) (by simp)
  have h2 : col 0 ≠ col 5 := h (0, 5) (by simp)
  have h3 : col 1 ≠ col 4 := h (1, 4) (by simp)
  have h4 : col 1 ≠ col 5 := h (1, 5) (by simp)
  have h5 : col 2 ≠ col 3 := h (2, 3) (by simp)
  have h6 : col 2 ≠ col 4 := h (2, 4) (by simp)
  have h7 : col 2 ≠ col 6 := h (2, 6) (by simp)
  have h8 : col 2 ≠ col 8 := h (2, 8) (by simp)
  have h9 : col 3 ≠ col 5 := h (3, 5) (by simp)
  have h10 : col 3 ≠ col 7 := h (3, 7) (by simp)
  have h11 : col 3 ≠ col 8 := h (3, 8) (by simp)
  have h12 : col 4 ≠ col 6 := h (4, 6) (by simp)
  have h13 : col 5 ≠ col 7 := h (5, 7) (by simp)
  have h14 : col 6 ≠ col 9 := h (6, 9) (by simp)
  have h15 : col 7 ≠ col 9 := h (7, 9) (by simp)
  have h16 : col 8 ≠ col 9 := h (8, 9) (by simp)
  rcases PEqualNP.Outside.L_lib_26288_aux.key (col 0) (col 1) (col 2) (col 3) (col 4) (col 5) (col 6) (col 7) (col 8) (col 9) with e0 | e1 | e2 | e3 | e4 | e5 | e6 | e7 | e8 | e9 | e10 | e11 | e12 | e13 | e14 | e15 | e16
  · exact h0 e0
  · exact h1 e1
  · exact h2 e2
  · exact h3 e3
  · exact h4 e4
  · exact h5 e5
  · exact h6 e6
  · exact h7 e7
  · exact h8 e8
  · exact h9 e9
  · exact h10 e10
  · exact h11 e11
  · exact h12 e12
  · exact h13 e13
  · exact h14 e14
  · exact h15 e15
  · exact h16 e16
