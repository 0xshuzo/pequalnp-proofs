import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_26292_aux

theorem same_color {a b u v : Fin 3}
    (huv : u ≠ v) (hau : a ≠ u) (hav : a ≠ v)
    (hbu : b ≠ u) (hbv : b ≠ v) : a = b := by
  revert huv hau hav hbu hbv
  fin_cases a <;> fin_cases b <;> fin_cases u <;> fin_cases v <;> decide

end PEqualNP.Outside.L_lib_26292_aux

theorem PEqualNP.Outside.L_lib_26292 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 8), (0, 9), (1, 4), (1, 5), (2, 4), (2, 8), (2, 9), (3, 5), (3, 8), (3, 9), (4, 6), (4, 9), (5, 7), (6, 7), (6, 9), (7, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst E
  rintro ⟨col, edge⟩
  have h01 := edge (0, 1) (by decide)
  have h08 := edge (0, 8) (by decide)
  have h09 := edge (0, 9) (by decide)
  have h14 := edge (1, 4) (by decide)
  have h15 := edge (1, 5) (by decide)
  have h24 := edge (2, 4) (by decide)
  have h28 := edge (2, 8) (by decide)
  have h29 := edge (2, 9) (by decide)
  have h35 := edge (3, 5) (by decide)
  have h38 := edge (3, 8) (by decide)
  have h39 := edge (3, 9) (by decide)
  have h46 := edge (4, 6) (by decide)
  have h49 := edge (4, 9) (by decide)
  have h57 := edge (5, 7) (by decide)
  have h67 := edge (6, 7) (by decide)
  have h69 := edge (6, 9) (by decide)
  have h79 := edge (7, 9) (by decide)
  have h89 := edge (8, 9) (by decide)
  have eq02 : col 0 = col 2 :=
    PEqualNP.Outside.L_lib_26292_aux.same_color h89 h08 h09 h28 h29
  have eq03 : col 0 = col 3 :=
    PEqualNP.Outside.L_lib_26292_aux.same_color h89 h08 h09 h38 h39
  have eq47 : col 4 = col 7 :=
    PEqualNP.Outside.L_lib_26292_aux.same_color h69 h46 h49 h67.symm h79
  have h04 : col 0 ≠ col 4 := by
    rw [eq02]
    exact h24
  have h50 : col 5 ≠ col 0 := by
    rw [eq03]
    exact h35.symm
  have h54 : col 5 ≠ col 4 := by
    rw [eq47]
    exact h57
  exact h15 (PEqualNP.Outside.L_lib_26292_aux.same_color h04 h01.symm h14 h50 h54)
