import Mathlib
import PEqualNP.Defs


theorem PEqualNP.Outside.L_lib_26285 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 4), (0, 7), (1, 5), (1, 6), (2, 4), (2, 8), (2, 9), (3, 5), (3, 8), (3, 9), (4, 6), (4, 9), (5, 7), (5, 9), (6, 9), (7, 9), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have h01 := h (0,1) (by simp)
  have h04 := h (0,4) (by simp)
  have h07 := h (0,7) (by simp)
  have h15 := h (1,5) (by simp)
  have h16 := h (1,6) (by simp)
  have h24 := h (2,4) (by simp)
  have h28 := h (2,8) (by simp)
  have h29 := h (2,9) (by simp)
  have h35 := h (3,5) (by simp)
  have h38 := h (3,8) (by simp)
  have h39 := h (3,9) (by simp)
  have h46 := h (4,6) (by simp)
  have h49 := h (4,9) (by simp)
  have h57 := h (5,7) (by simp)
  have h59 := h (5,9) (by simp)
  have h69 := h (6,9) (by simp)
  have h79 := h (7,9) (by simp)
  have h89 := h (8,9) (by simp)
  clear h
  simp only at h01 h04 h07 h15 h16 h24 h28 h29 h35 h38 h39 h46 h49 h57 h59 h69 h79 h89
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
  fin_cases a9 <;> fin_cases a4 <;> simp_all <;> fin_cases a6 <;> simp_all <;> fin_cases a0 <;> simp_all <;> fin_cases a7 <;> simp_all <;> fin_cases a5 <;> simp_all <;> fin_cases a1 <;> simp_all <;> fin_cases a2 <;> simp_all <;> fin_cases a3 <;> simp_all <;> fin_cases a8 <;> simp_all
