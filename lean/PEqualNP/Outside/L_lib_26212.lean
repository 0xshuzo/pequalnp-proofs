import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26212 :
    ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 6), (0, 8), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 7), (4, 5), (4, 8), (5, 6), (5, 7)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ a b c d e f g h i : Fin 3, ((a != b) && (a != g) && (a != i) && (b != h) && (b != i) && (c != e) && (c != f) && (c != g) && (d != e) && (d != f) && (d != h) && (e != f) && (e != i) && (f != g) && (f != h)) = false := by decide
  have hk := key (col 0) (col 1) (col 2) (col 3) (col 4) (col 5) (col 6) (col 7) (col 8)
  have h01 : col 0 ≠ col 1 := h (0, 1) (by simp)
  have h06 : col 0 ≠ col 6 := h (0, 6) (by simp)
  have h08 : col 0 ≠ col 8 := h (0, 8) (by simp)
  have h17 : col 1 ≠ col 7 := h (1, 7) (by simp)
  have h18 : col 1 ≠ col 8 := h (1, 8) (by simp)
  have h24 : col 2 ≠ col 4 := h (2, 4) (by simp)
  have h25 : col 2 ≠ col 5 := h (2, 5) (by simp)
  have h26 : col 2 ≠ col 6 := h (2, 6) (by simp)
  have h34 : col 3 ≠ col 4 := h (3, 4) (by simp)
  have h35 : col 3 ≠ col 5 := h (3, 5) (by simp)
  have h37 : col 3 ≠ col 7 := h (3, 7) (by simp)
  have h45 : col 4 ≠ col 5 := h (4, 5) (by simp)
  have h48 : col 4 ≠ col 8 := h (4, 8) (by simp)
  have h56 : col 5 ≠ col 6 := h (5, 6) (by simp)
  have h57 : col 5 ≠ col 7 := h (5, 7) (by simp)
  simp [bne_iff_ne, h01, h06, h08, h17, h18, h24, h25, h26, h34, h35, h37, h45, h48, h56, h57] at hk
