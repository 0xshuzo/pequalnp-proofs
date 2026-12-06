import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26331 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 7), (0, 8), (1, 3), (1, 4), (1, 5), (1, 7), (1, 9), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 9), (4, 6), (4, 8), (4, 9), (5, 6)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have e0 : col 0 ≠ col 2 := h (0, 2) (by decide)
  have e1 : col 0 ≠ col 7 := h (0, 7) (by decide)
  have e2 : col 0 ≠ col 8 := h (0, 8) (by decide)
  have e3 : col 1 ≠ col 3 := h (1, 3) (by decide)
  have e4 : col 1 ≠ col 4 := h (1, 4) (by decide)
  have e5 : col 1 ≠ col 5 := h (1, 5) (by decide)
  have e6 : col 1 ≠ col 7 := h (1, 7) (by decide)
  have e7 : col 1 ≠ col 9 := h (1, 9) (by decide)
  have e8 : col 2 ≠ col 4 := h (2, 4) (by decide)
  have e9 : col 2 ≠ col 6 := h (2, 6) (by decide)
  have e10 : col 2 ≠ col 7 := h (2, 7) (by decide)
  have e11 : col 2 ≠ col 8 := h (2, 8) (by decide)
  have e12 : col 3 ≠ col 5 := h (3, 5) (by decide)
  have e13 : col 3 ≠ col 9 := h (3, 9) (by decide)
  have e14 : col 4 ≠ col 6 := h (4, 6) (by decide)
  have e15 : col 4 ≠ col 8 := h (4, 8) (by decide)
  have e16 : col 4 ≠ col 9 := h (4, 9) (by decide)
  have e17 : col 5 ≠ col 6 := h (5, 6) (by decide)
  clear h
  generalize col 0 = c0 at *
  generalize col 1 = c1 at *
  generalize col 2 = c2 at *
  generalize col 3 = c3 at *
  generalize col 4 = c4 at *
  generalize col 5 = c5 at *
  generalize col 6 = c6 at *
  generalize col 7 = c7 at *
  generalize col 8 = c8 at *
  generalize col 9 = c9 at *
  fin_cases c1
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c0
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c0
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c0
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c6
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c0
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c0
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c6
  try simp at *
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c0
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *

