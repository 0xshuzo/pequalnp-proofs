import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26224_aux

private theorem remaining : ∀ a b c d : Fin 3,
    a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → d = c := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

end PEqualNP.Outside.L_lib_26224_aux

open PEqualNP.Outside.L_lib_26224_aux in
theorem PEqualNP.Outside.L_lib_26224 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 2), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 7), (2, 4), (2, 8), (3, 4), (3, 5), (3, 6), (5, 6), (7, 8)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst E
  rintro ⟨col, h⟩
  have h05 := h (0, 5) (by decide)
  have h06 := h (0, 6) (by decide)
  have h07 := h (0, 7) (by decide)
  have h08 := h (0, 8) (by decide)
  have h56 := h (5, 6) (by decide)
  have h78 := h (7, 8) (by decide)
  have h3 : col 3 = col 0 :=
    remaining _ _ _ _ h56 h05.symm h06.symm (h (3, 5) (by decide)).symm (h (3, 6) (by decide)).symm
  have h1 : col 1 = col 8 :=
    remaining _ _ _ _ h07 h08 h78 (h (0, 1) (by decide)) (h (1, 7) (by decide)).symm
  have h2 : col 2 = col 7 :=
    remaining _ _ _ _ h08 h07 h78.symm (h (0, 2) (by decide)) (h (2, 8) (by decide)).symm
  have h04 : col 0 ≠ col 4 := h3 ▸ h (3, 4) (by decide)
  have h74 : col 7 ≠ col 4 := h2 ▸ h (2, 4) (by decide)
  have h84 : col 8 ≠ col 4 := h1 ▸ h (1, 4) (by decide)
  exact h04 (remaining _ _ _ _ h78 h07.symm h08.symm h74 h84).symm
