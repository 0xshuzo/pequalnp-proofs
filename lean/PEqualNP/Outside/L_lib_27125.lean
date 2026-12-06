import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27125

set_option synthInstance.maxSize 10000000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxHeartbeats 0 in
theorem key : ¬ (∃ x10, x10 < 3 ∧ ∃ x0, x0 < 3 ∧ x0 ≠ x10 ∧ ∃ x7, x7 < 3 ∧ x0 ≠ x7 ∧ x7 ≠ x10 ∧ ∃ x1, x1 < 3 ∧ x1 ≠ x10 ∧ ∃ x9, x9 < 3 ∧ x1 ≠ x9 ∧ x9 ≠ x10 ∧ ∃ x3, x3 < 3 ∧ x1 ≠ x3 ∧ x3 ≠ x9 ∧ ∃ x4, x4 < 3 ∧ x3 ≠ x4 ∧ x4 ≠ x9 ∧ ∃ x14, x14 < 3 ∧ x1 ≠ x14 ∧ x3 ≠ x14 ∧ ∃ x11, x11 < 3 ∧ x4 ≠ x11 ∧ x11 ≠ x14 ∧ ∃ x5, x5 < 3 ∧ x0 ≠ x5 ∧ x5 ≠ x11 ∧ ∃ x12, x12 < 3 ∧ x0 ≠ x12 ∧ x5 ≠ x12 ∧ ∃ x15, x15 < 3 ∧ x5 ≠ x15 ∧ x10 ≠ x15 ∧ ∃ x2, x2 < 3 ∧ x2 ≠ x12 ∧ x2 ≠ x15 ∧ ∃ x6, x6 < 3 ∧ x6 ≠ x7 ∧ x6 ≠ x12 ∧ ∃ x8, x8 < 3 ∧ x2 ≠ x8 ∧ x6 ≠ x8 ∧ ∃ x13, x13 < 3 ∧ x7 ≠ x13 ∧ x8 ≠ x13 ∧ x13 ≠ x15 ∧ True) := by
  decide +kernel

end PEqualNP.Outside.L_lib_27125

theorem PEqualNP.Outside.L_lib_27125 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 5), (0, 7), (0, 10), (0, 12), (1, 3), (1, 9), (1, 10), (1, 14), (2, 8), (2, 12), (2, 15), (3, 4), (3, 9), (3, 14), (4, 9), (4, 11), (5, 11), (5, 12), (5, 15), (6, 7), (6, 8), (6, 12), (7, 10), (7, 13), (8, 13), (9, 10), (10, 15), (11, 14), (13, 15)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE hc
  subst hE
  obtain ⟨col, h⟩ := hc
  exact PEqualNP.Outside.L_lib_27125.key ⟨(col 10).val, (col 10).isLt, (col 0).val, (col 0).isLt, fun hh => h (0, 10) (by simp) (Fin.ext hh), (col 7).val, (col 7).isLt, fun hh => h (0, 7) (by simp) (Fin.ext hh), fun hh => h (7, 10) (by simp) (Fin.ext hh), (col 1).val, (col 1).isLt, fun hh => h (1, 10) (by simp) (Fin.ext hh), (col 9).val, (col 9).isLt, fun hh => h (1, 9) (by simp) (Fin.ext hh), fun hh => h (9, 10) (by simp) (Fin.ext hh), (col 3).val, (col 3).isLt, fun hh => h (1, 3) (by simp) (Fin.ext hh), fun hh => h (3, 9) (by simp) (Fin.ext hh), (col 4).val, (col 4).isLt, fun hh => h (3, 4) (by simp) (Fin.ext hh), fun hh => h (4, 9) (by simp) (Fin.ext hh), (col 14).val, (col 14).isLt, fun hh => h (1, 14) (by simp) (Fin.ext hh), fun hh => h (3, 14) (by simp) (Fin.ext hh), (col 11).val, (col 11).isLt, fun hh => h (4, 11) (by simp) (Fin.ext hh), fun hh => h (11, 14) (by simp) (Fin.ext hh), (col 5).val, (col 5).isLt, fun hh => h (0, 5) (by simp) (Fin.ext hh), fun hh => h (5, 11) (by simp) (Fin.ext hh), (col 12).val, (col 12).isLt, fun hh => h (0, 12) (by simp) (Fin.ext hh), fun hh => h (5, 12) (by simp) (Fin.ext hh), (col 15).val, (col 15).isLt, fun hh => h (5, 15) (by simp) (Fin.ext hh), fun hh => h (10, 15) (by simp) (Fin.ext hh), (col 2).val, (col 2).isLt, fun hh => h (2, 12) (by simp) (Fin.ext hh), fun hh => h (2, 15) (by simp) (Fin.ext hh), (col 6).val, (col 6).isLt, fun hh => h (6, 7) (by simp) (Fin.ext hh), fun hh => h (6, 12) (by simp) (Fin.ext hh), (col 8).val, (col 8).isLt, fun hh => h (2, 8) (by simp) (Fin.ext hh), fun hh => h (6, 8) (by simp) (Fin.ext hh), (col 13).val, (col 13).isLt, fun hh => h (7, 13) (by simp) (Fin.ext hh), fun hh => h (8, 13) (by simp) (Fin.ext hh), fun hh => h (13, 15) (by simp) (Fin.ext hh), trivial⟩
