import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26279

lemma key : ∀ a0 a5 : Fin 3, a0 ≠ a5 → ∀ a6 : Fin 3, a0 ≠ a6 → ∀ a8 : Fin 3, a0 ≠ a8 →
    ∀ a3 : Fin 3, a3 ≠ a6 → a3 ≠ a8 → ∀ a4 : Fin 3, a3 ≠ a4 → a4 ≠ a5 →
    ∀ a2 : Fin 3, a2 ≠ a3 → a2 ≠ a4 → a2 ≠ a5 →
    ∀ a9 : Fin 3, a3 ≠ a9 → a4 ≠ a9 → a8 ≠ a9 →
    ∀ a7 : Fin 3, a2 ≠ a7 → a6 ≠ a7 →
    ∀ a1 : Fin 3, a1 ≠ a7 → a1 ≠ a8 → a1 ≠ a9 → False := by
  decide

end PEqualNP.Outside.L_lib_26279

theorem PEqualNP.Outside.L_lib_26279 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 5), (0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 3), (2, 4), (2, 5), (2, 7), (3, 4), (3, 6), (3, 8), (3, 9), (4, 5), (4, 9), (6, 7), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  rintro ⟨col, h⟩
  subst hE
  have h05 := h (0, 5) (by simp)
  have h06 := h (0, 6) (by simp)
  have h08 := h (0, 8) (by simp)
  have h17 := h (1, 7) (by simp)
  have h18 := h (1, 8) (by simp)
  have h19 := h (1, 9) (by simp)
  have h23 := h (2, 3) (by simp)
  have h24 := h (2, 4) (by simp)
  have h25 := h (2, 5) (by simp)
  have h27 := h (2, 7) (by simp)
  have h34 := h (3, 4) (by simp)
  have h36 := h (3, 6) (by simp)
  have h38 := h (3, 8) (by simp)
  have h39 := h (3, 9) (by simp)
  have h45 := h (4, 5) (by simp)
  have h49 := h (4, 9) (by simp)
  have h67 := h (6, 7) (by simp)
  have h89 := h (8, 9) (by simp)
  exact PEqualNP.Outside.L_lib_26279.key (col 0) (col 5) h05 (col 6) h06 (col 8) h08
    (col 3) h36 h38 (col 4) h34 h45 (col 2) h23 h24 h25 (col 9) h39 h49 h89
    (col 7) h27 h67 (col 1) h17 h18 h19
