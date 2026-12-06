import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxRecDepth 100000 in

theorem PEqualNP.Outside.L_lib_26259 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 4), (0, 8), (1, 2), (1, 6), (1, 9), (2, 3), (2, 7), (3, 4), (3, 5), (3, 6), (3, 8), (4, 6), (5, 6), (5, 7), (6, 9), (7, 9), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, h⟩
  subst hE
  have h0 : col 0 ≠ col 3 := h (0, 3) (by simp)
  have h1 : col 0 ≠ col 4 := h (0, 4) (by simp)
  have h2 : col 0 ≠ col 8 := h (0, 8) (by simp)
  have h3 : col 1 ≠ col 2 := h (1, 2) (by simp)
  have h4 : col 1 ≠ col 6 := h (1, 6) (by simp)
  have h5 : col 1 ≠ col 9 := h (1, 9) (by simp)
  have h6 : col 2 ≠ col 3 := h (2, 3) (by simp)
  have h7 : col 2 ≠ col 7 := h (2, 7) (by simp)
  have h8 : col 3 ≠ col 4 := h (3, 4) (by simp)
  have h9 : col 3 ≠ col 5 := h (3, 5) (by simp)
  have h10 : col 3 ≠ col 6 := h (3, 6) (by simp)
  have h11 : col 3 ≠ col 8 := h (3, 8) (by simp)
  have h12 : col 4 ≠ col 6 := h (4, 6) (by simp)
  have h13 : col 5 ≠ col 6 := h (5, 6) (by simp)
  have h14 : col 5 ≠ col 7 := h (5, 7) (by simp)
  have h15 : col 6 ≠ col 9 := h (6, 9) (by simp)
  have h16 : col 7 ≠ col 9 := h (7, 9) (by simp)
  have h17 : col 8 ≠ col 9 := h (8, 9) (by simp)
  clear h
  generalize col 0 = a0 at *
  generalize col 1 = a1 at *
  generalize col 2 = a2 at *
  generalize col 3 = a3 at *
  generalize col 4 = a4 at *
  generalize col 5 = a5 at *
  generalize col 6 = a6 at *
  generalize col 7 = a7 at *
  generalize col 8 = a8 at *
  generalize col 9 = a9 at *
  revert a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  decide +kernel
