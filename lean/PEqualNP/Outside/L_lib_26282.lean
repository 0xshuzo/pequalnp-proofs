import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26282

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxHeartbeats 0 in
theorem key : ¬ (∃ x0, x0 < 3 ∧ ∃ x1, x1 < 3 ∧ ∃ x2, x2 < 3 ∧ x0 ≠ x2 ∧ ∃ x3, x3 < 3 ∧ x2 ≠ x3 ∧ ∃ x4, x4 < 3 ∧ x1 ≠ x4 ∧ x2 ≠ x4 ∧ ∃ x5, x5 < 3 ∧ x0 ≠ x5 ∧ ∃ x6, x6 < 3 ∧ x2 ≠ x6 ∧ x5 ≠ x6 ∧ ∃ x7, x7 < 3 ∧ x2 ≠ x7 ∧ x4 ≠ x7 ∧ x6 ≠ x7 ∧ ∃ x8, x8 < 3 ∧ x0 ≠ x8 ∧ x1 ≠ x8 ∧ x3 ≠ x8 ∧ ∃ x9, x9 < 3 ∧ x1 ≠ x9 ∧ x3 ≠ x9 ∧ x5 ≠ x9 ∧ x6 ≠ x9 ∧ x8 ≠ x9 ∧ True) := by
  decide +kernel

end PEqualNP.Outside.L_lib_26282

theorem PEqualNP.Outside.L_lib_26282 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 5), (0, 8), (1, 4), (1, 8), (1, 9), (2, 3), (2, 4), (2, 6), (2, 7), (3, 8), (3, 9), (4, 7), (5, 6), (5, 9), (6, 7), (6, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE hc
  subst hE
  obtain ⟨col, h⟩ := hc
  exact PEqualNP.Outside.L_lib_26282.key ⟨(col 0).val, (col 0).isLt, (col 1).val, (col 1).isLt, (col 2).val, (col 2).isLt, fun hh => h (0, 2) (by simp) (Fin.ext hh), (col 3).val, (col 3).isLt, fun hh => h (2, 3) (by simp) (Fin.ext hh), (col 4).val, (col 4).isLt, fun hh => h (1, 4) (by simp) (Fin.ext hh), fun hh => h (2, 4) (by simp) (Fin.ext hh), (col 5).val, (col 5).isLt, fun hh => h (0, 5) (by simp) (Fin.ext hh), (col 6).val, (col 6).isLt, fun hh => h (2, 6) (by simp) (Fin.ext hh), fun hh => h (5, 6) (by simp) (Fin.ext hh), (col 7).val, (col 7).isLt, fun hh => h (2, 7) (by simp) (Fin.ext hh), fun hh => h (4, 7) (by simp) (Fin.ext hh), fun hh => h (6, 7) (by simp) (Fin.ext hh), (col 8).val, (col 8).isLt, fun hh => h (0, 8) (by simp) (Fin.ext hh), fun hh => h (1, 8) (by simp) (Fin.ext hh), fun hh => h (3, 8) (by simp) (Fin.ext hh), (col 9).val, (col 9).isLt, fun hh => h (1, 9) (by simp) (Fin.ext hh), fun hh => h (3, 9) (by simp) (Fin.ext hh), fun hh => h (5, 9) (by simp) (Fin.ext hh), fun hh => h (6, 9) (by simp) (Fin.ext hh), fun hh => h (8, 9) (by simp) (Fin.ext hh), trivial⟩
