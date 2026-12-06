import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26373

lemma key : ∀ v0 v5 : Fin 3, v0 ≠ v5 → ∀ v2 : Fin 3, v0 ≠ v2 → v2 ≠ v5 →
    ∀ v3 : Fin 3, v2 ≠ v3 → v3 ≠ v5 → ∀ v7 : Fin 3, v2 ≠ v7 → v3 ≠ v7 →
    ∀ v1 : Fin 3, v1 ≠ v3 → v1 ≠ v5 → ∀ v6 : Fin 3, v1 ≠ v6 → v6 ≠ v7 →
    ∀ v8 : Fin 3, v1 ≠ v8 → v6 ≠ v8 → ∀ v9 : Fin 3, v0 ≠ v9 → v8 ≠ v9 →
    ∀ v4 : Fin 3, v4 ≠ v5 → v4 ≠ v6 → v4 ≠ v9 → False := by
  decide

end PEqualNP.Outside.L_lib_26373

open PEqualNP.Outside.L_lib_26373 in

theorem PEqualNP.Outside.L_lib_26373 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 5), (0, 9), (1, 3), (1, 5), (1, 6), (1, 8), (2, 3), (2, 5), (2, 7), (3, 5), (3, 7), (4, 5), (4, 6), (4, 9), (6, 7), (6, 8), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, h⟩
  subst hE
  exact key (col 0) (col 5) (h (0,5) (by simp)) (col 2) (h (0,2) (by simp)) (h (2,5) (by simp))
    (col 3) (h (2,3) (by simp)) (h (3,5) (by simp)) (col 7) (h (2,7) (by simp)) (h (3,7) (by simp))
    (col 1) (h (1,3) (by simp)) (h (1,5) (by simp)) (col 6) (h (1,6) (by simp)) (h (6,7) (by simp))
    (col 8) (h (1,8) (by simp)) (h (6,8) (by simp)) (col 9) (h (0,9) (by simp)) (h (8,9) (by simp))
    (col 4) (h (4,5) (by simp)) (h (4,6) (by simp)) (h (4,9) (by simp))
