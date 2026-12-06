import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26319 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 5), (0, 6), (0, 8), (0, 9), (1, 2), (1, 5), (1, 8), (2, 3), (2, 4), (2, 9), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (7, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, or_false, forall_eq] at h
  obtain ⟨h03, h05, h06, h08, h09, h12, h15, h18, h23, h24, h29, h35, h46, h47, h48, h56, h57, h79⟩ := h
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
  revert a0 a3 a5 a6 a2 a4 a7 a8 a9 a1
  decide
