import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26310_aux

theorem key : ∀ c5 c6 : Fin 3, c5 ≠ c6 → ∀ c7 : Fin 3, c5 ≠ c7 → c6 ≠ c7 →
    ∀ c1 : Fin 3, c1 ≠ c5 → c1 ≠ c6 → ∀ c2 : Fin 3, c2 ≠ c5 → c2 ≠ c7 →
    ∀ c3 : Fin 3, c3 ≠ c6 → c3 ≠ c7 → ∀ c0 : Fin 3, c0 ≠ c1 → c0 ≠ c2 →
    ∀ c4 : Fin 3, c3 ≠ c4 → ∀ c8 : Fin 3, c0 ≠ c8 → c4 ≠ c8 →
    ∀ c9 : Fin 3, c3 ≠ c9 → c4 ≠ c9 → c8 ≠ c9 → False := by
  decide

end PEqualNP.Outside.L_lib_26310_aux

theorem PEqualNP.Outside.L_lib_26310 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 2), (0, 8), (1, 5), (1, 6), (2, 5), (2, 7), (3, 4), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9), (5, 6), (5, 7), (6, 7), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  have h01 := h (0, 1) (by simp)
  have h02 := h (0, 2) (by simp)
  have h08 := h (0, 8) (by simp)
  have h15 := h (1, 5) (by simp)
  have h16 := h (1, 6) (by simp)
  have h25 := h (2, 5) (by simp)
  have h27 := h (2, 7) (by simp)
  have h34 := h (3, 4) (by simp)
  have h36 := h (3, 6) (by simp)
  have h37 := h (3, 7) (by simp)
  have h39 := h (3, 9) (by simp)
  have h48 := h (4, 8) (by simp)
  have h49 := h (4, 9) (by simp)
  have h56 := h (5, 6) (by simp)
  have h57 := h (5, 7) (by simp)
  have h67 := h (6, 7) (by simp)
  have h89 := h (8, 9) (by simp)
  exact PEqualNP.Outside.L_lib_26310_aux.key (col 5) (col 6) h56 (col 7) h57 h67
    (col 1) h15 h16 (col 2) h25 h27 (col 3) h36 h37 (col 0) h01 h02
    (col 4) h34 (col 8) h08 h48 (col 9) h39 h49 h89
