import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in

theorem PEqualNP.Outside.L_lib_26221 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 5), (0, 8), (1, 2), (1, 4), (1, 8), (2, 3), (2, 7), (2, 8), (3, 5), (3, 8), (4, 6), (4, 8), (5, 7), (6, 7), (6, 8)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have h01 := h (0,1) (by simp)
  have h05 := h (0,5) (by simp)
  have h08 := h (0,8) (by simp)
  have h12 := h (1,2) (by simp)
  have h14 := h (1,4) (by simp)
  have h18 := h (1,8) (by simp)
  have h23 := h (2,3) (by simp)
  have h27 := h (2,7) (by simp)
  have h28 := h (2,8) (by simp)
  have h35 := h (3,5) (by simp)
  have h38 := h (3,8) (by simp)
  have h46 := h (4,6) (by simp)
  have h48 := h (4,8) (by simp)
  have h57 := h (5,7) (by simp)
  have h67 := h (6,7) (by simp)
  have h68 := h (6,8) (by simp)
  simp only at h01 h05 h08 h12 h14 h18 h23 h27 h28 h35 h38 h46 h48 h57 h67 h68
  generalize col 0 = a0 at *
  generalize col 1 = a1 at *
  generalize col 2 = a2 at *
  generalize col 3 = a3 at *
  generalize col 4 = a4 at *
  generalize col 5 = a5 at *
  generalize col 6 = a6 at *
  generalize col 7 = a7 at *
  generalize col 8 = a8 at *
  revert a0 a1 a2 a3 a4 a5 a6 a7 a8
  decide +kernel
