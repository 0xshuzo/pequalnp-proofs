import Mathlib
import PEqualNP.Defs


theorem PEqualNP.Outside.L_lib_26230 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 2), (0, 3), (0, 5), (1, 2), (1, 4), (1, 6), (2, 3), (2, 6), (3, 8), (4, 5), (4, 6), (5, 7), (6, 7), (6, 8), (7, 8)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, h⟩
  subst hE
  have h01 := h (0,1) (by simp)
  have h02 := h (0,2) (by simp)
  have h03 := h (0,3) (by simp)
  have h05 := h (0,5) (by simp)
  have h12 := h (1,2) (by simp)
  have h14 := h (1,4) (by simp)
  have h16 := h (1,6) (by simp)
  have h23 := h (2,3) (by simp)
  have h26 := h (2,6) (by simp)
  have h38 := h (3,8) (by simp)
  have h45 := h (4,5) (by simp)
  have h46 := h (4,6) (by simp)
  have h57 := h (5,7) (by simp)
  have h67 := h (6,7) (by simp)
  have h68 := h (6,8) (by simp)
  have h78 := h (7,8) (by simp)
  clear h
  simp only [ne_eq, Fin.ext_iff] at *
  have l0 := (col 0).isLt
  have l1 := (col 1).isLt
  have l2 := (col 2).isLt
  have l3 := (col 3).isLt
  have l4 := (col 4).isLt
  have l5 := (col 5).isLt
  have l6 := (col 6).isLt
  have l7 := (col 7).isLt
  have l8 := (col 8).isLt
  omega
