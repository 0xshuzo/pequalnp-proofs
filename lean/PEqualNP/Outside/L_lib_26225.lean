import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_26225 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 6), (0, 7), (1, 3), (1, 6), (1, 8), (2, 3), (2, 4), (2, 5), (2, 7), (2, 8), (4, 5), (4, 6), (5, 6), (7, 8)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ v : Fin 9 → Fin 3, ¬ (v 0 ≠ v 3 ∧ v 0 ≠ v 6 ∧ v 0 ≠ v 7 ∧ v 1 ≠ v 3 ∧ v 1 ≠ v 6 ∧ v 1 ≠ v 8 ∧ v 2 ≠ v 3 ∧ v 2 ≠ v 4 ∧ v 2 ≠ v 5 ∧ v 2 ≠ v 7 ∧ v 2 ≠ v 8 ∧ v 4 ≠ v 5 ∧ v 4 ≠ v 6 ∧ v 5 ≠ v 6 ∧ v 7 ≠ v 8) := by decide
  exact key (fun i => col i.val) ⟨h (0, 3) (by decide), h (0, 6) (by decide), h (0, 7) (by decide), h (1, 3) (by decide), h (1, 6) (by decide), h (1, 8) (by decide), h (2, 3) (by decide), h (2, 4) (by decide), h (2, 5) (by decide), h (2, 7) (by decide), h (2, 8) (by decide), h (4, 5) (by decide), h (4, 6) (by decide), h (5, 6) (by decide), h (7, 8) (by decide)⟩
