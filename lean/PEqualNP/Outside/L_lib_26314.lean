import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26314_aux

set_option synthInstance.maxSize 100000 in
set_option maxHeartbeats 4000000 in
theorem key : ∀ a0 a4 : Fin 3, a0 ≠ a4 →
    ∀ a6 : Fin 3, a0 ≠ a6 →
    ∀ a9 : Fin 3, a0 ≠ a9 →
    ∀ a3 : Fin 3, a3 ≠ a4 → a3 ≠ a6 →
    ∀ a8 : Fin 3, a4 ≠ a8 → a8 ≠ a9 →
    ∀ a1 : Fin 3, a1 ≠ a6 → a1 ≠ a8 → a1 ≠ a9 →
    ∀ a2 : Fin 3, a2 ≠ a3 → a2 ≠ a9 →
    ∀ a5 : Fin 3, a2 ≠ a5 → a5 ≠ a6 →
    ∀ a7 : Fin 3, a1 ≠ a7 → a2 ≠ a7 → a5 ≠ a7 → a7 ≠ a9 → False := by
  decide

end PEqualNP.Outside.L_lib_26314_aux

theorem PEqualNP.Outside.L_lib_26314 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 6), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 3), (2, 5), (2, 7), (2, 9), (3, 4), (3, 6), (4, 8), (5, 6), (5, 7), (7, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  exact PEqualNP.Outside.L_lib_26314_aux.key (col 0) (col 4) (h (0, 4) (by decide))
    (col 6) (h (0, 6) (by decide)) (col 9) (h (0, 9) (by decide))
    (col 3) (h (3, 4) (by decide)) (h (3, 6) (by decide))
    (col 8) (h (4, 8) (by decide)) (h (8, 9) (by decide))
    (col 1) (h (1, 6) (by decide)) (h (1, 8) (by decide)) (h (1, 9) (by decide))
    (col 2) (h (2, 3) (by decide)) (h (2, 9) (by decide))
    (col 5) (h (2, 5) (by decide)) (h (5, 6) (by decide))
    (col 7) (h (1, 7) (by decide)) (h (2, 7) (by decide)) (h (5, 7) (by decide)) (h (7, 9) (by decide))
