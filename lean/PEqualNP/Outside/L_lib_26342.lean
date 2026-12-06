import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26342

lemma key : ∀ a0 a2 : Fin 3, a0 ≠ a2 → ∀ a4 : Fin 3, a0 ≠ a4 → a2 ≠ a4 →
    ∀ a3 : Fin 3, a0 ≠ a3 → ∀ a8 : Fin 3, a0 ≠ a8 → a3 ≠ a8 → a4 ≠ a8 →
    ∀ a1 : Fin 3, a1 ≠ a2 → a1 ≠ a4 → ∀ a9 : Fin 3, a1 ≠ a9 → a8 ≠ a9 →
    ∀ a5 : Fin 3, a4 ≠ a5 → ∀ a6 : Fin 3, a5 ≠ a6 → a6 ≠ a9 →
    ∀ a7 : Fin 3, a3 ≠ a7 → a5 ≠ a7 → a6 ≠ a7 → False := by
  decide

end PEqualNP.Outside.L_lib_26342

open PEqualNP.Outside.L_lib_26342 in

theorem PEqualNP.Outside.L_lib_26342 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 3), (0, 4), (0, 8), (1, 2), (1, 4), (1, 9), (2, 4), (3, 7), (3, 8), (4, 5), (4, 8), (5, 6), (5, 7), (6, 7), (6, 9), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have h1 := h (0,2) (by simp)
  have h2 := h (0,3) (by simp)
  have h3 := h (0,4) (by simp)
  have h4 := h (0,8) (by simp)
  have h5 := h (1,2) (by simp)
  have h6 := h (1,4) (by simp)
  have h7 := h (1,9) (by simp)
  have h8 := h (2,4) (by simp)
  have h9 := h (3,7) (by simp)
  have h10 := h (3,8) (by simp)
  have h11 := h (4,5) (by simp)
  have h12 := h (4,8) (by simp)
  have h13 := h (5,6) (by simp)
  have h14 := h (5,7) (by simp)
  have h15 := h (6,7) (by simp)
  have h16 := h (6,9) (by simp)
  have h17 := h (8,9) (by simp)
  exact key (col 0) (col 2) h1 (col 4) h3 h8 (col 3) h2 (col 8) h4 h10 h12 (col 1) h5 h6 (col 9) h7 h17 (col 5) h11 (col 6) h13 h16 (col 7) h9 h14 h15
