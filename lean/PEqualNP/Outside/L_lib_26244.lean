import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem PEqualNP.Outside.L_lib_26244 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 4), (0, 7), (0, 8), (1, 3), (1, 4), (1, 6), (2, 4), (2, 5), (2, 8), (2, 9), (3, 5), (3, 6), (3, 9), (5, 6), (5, 7), (5, 9), (6, 7), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  simp only [List.mem_cons, forall_eq_or_imp, forall_eq, List.not_mem_nil, or_false, false_implies, implies_true, and_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  generalize col 0 = a at *
  generalize col 1 = b at *
  generalize col 2 = c at *
  generalize col 3 = d at *
  generalize col 4 = e at *
  generalize col 5 = f at *
  generalize col 6 = g at *
  generalize col 7 = i at *
  generalize col 8 = j at *
  generalize col 9 = k at *
  revert a b c d e f g i j k
  decide +revert
