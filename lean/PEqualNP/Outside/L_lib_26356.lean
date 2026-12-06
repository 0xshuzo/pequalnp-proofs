import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26356 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 3), (2, 5), (2, 7), (3, 4), (3, 6), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9), (7, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  simp only [List.mem_cons, forall_eq_or_imp, forall_eq, List.not_mem_nil, or_false, false_implies, implies_true, and_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  generalize col 0 = a at *
  generalize col 2 = c at *
  generalize col 6 = g at *
  generalize col 8 = i at *
  generalize col 1 = b at *
  generalize col 7 = h at *
  generalize col 9 = j at *
  generalize col 3 = d at *
  generalize col 5 = f at *
  generalize col 4 = e at *
  revert a b c d e f g h i j
  decide
