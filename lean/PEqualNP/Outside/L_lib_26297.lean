import Mathlib.Data.Fintype.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26297_aux

theorem core : ∀ a0 a4 : Fin 3, a0 ≠ a4 → ∀ a5 : Fin 3, a0 ≠ a5 → a4 ≠ a5 →
    ∀ a6 : Fin 3, a0 ≠ a6 → a4 ≠ a6 → ∀ a7 : Fin 3, a0 ≠ a7 → a5 ≠ a7 →
    ∀ a9 : Fin 3, a4 ≠ a9 → a5 ≠ a9 → ∀ a1 : Fin 3, a1 ≠ a6 → a1 ≠ a7 →
    ∀ a2 : Fin 3, a2 ≠ a4 → a2 ≠ a9 → ∀ a3 : Fin 3, a3 ≠ a5 → a3 ≠ a9 →
    ∀ a8 : Fin 3, a1 ≠ a8 → a2 ≠ a8 → a3 ≠ a8 → False := by
  decide

end PEqualNP.Outside.L_lib_26297_aux

theorem PEqualNP.Outside.L_lib_26297 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (2, 4), (2, 8), (2, 9), (3, 5), (3, 8), (3, 9), (4, 5), (4, 6), (4, 9), (5, 7), (5, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h04, h05, h06, h07, h16, h17, h18, h24, h28, h29, h35, h38, h39, h45, h46, h49, h57, h59⟩ := h
  exact PEqualNP.Outside.L_lib_26297_aux.core (col 0) (col 4) h04 (col 5) h05 h45 (col 6) h06 h46
    (col 7) h07 h57 (col 9) h49 h59 (col 1) h16 h17 (col 2) h24 h29 (col 3) h35 h39 (col 8) h18 h28 h38
