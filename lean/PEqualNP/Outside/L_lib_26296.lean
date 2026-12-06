import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26296_aux

set_option maxRecDepth 100000 in
theorem key : ∀ a1 a0 : Fin 3, a0 ≠ a1 → ∀ a6 : Fin 3, a0 ≠ a6 → a1 ≠ a6 →
    ∀ a3 : Fin 3, a1 ≠ a3 → a3 ≠ a6 → ∀ a4 : Fin 3, a1 ≠ a4 → a4 ≠ a6 →
    ∀ a5 : Fin 3, a1 ≠ a5 → a4 ≠ a5 → ∀ a7 : Fin 3, a0 ≠ a7 → a5 ≠ a7 →
    ∀ a8 : Fin 3, a1 ≠ a8 → a3 ≠ a8 → ∀ a2 : Fin 3, a1 ≠ a2 → a2 ≠ a8 →
    ∀ a9 : Fin 3, a2 ≠ a9 → a6 ≠ a9 → a7 ≠ a9 → False := by
  decide

end PEqualNP.Outside.L_lib_26296_aux

theorem PEqualNP.Outside.L_lib_26296 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 8), (2, 8), (2, 9), (3, 6), (3, 8), (4, 5), (4, 6), (5, 7), (6, 9), (7, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h01, h06, h07, h12, h13, h14, h15, h16, h18, h28, h29, h36, h38, h45, h46, h57,
    h69, h79⟩ := h
  exact PEqualNP.Outside.L_lib_26296_aux.key (col 1) (col 0) h01 (col 6) h06 h16
    (col 3) h13 h36 (col 4) h14 h46 (col 5) h15 h45 (col 7) h07 h57
    (col 8) h18 h38 (col 2) h12 h28 (col 9) h29 h69 h79
