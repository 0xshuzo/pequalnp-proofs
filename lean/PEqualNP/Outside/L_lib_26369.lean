import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26369_aux

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem no3col : ¬ ∃ g : Fin 10 → Fin 3,
    g 0 ≠ g 1 ∧ g 0 ≠ g 6 ∧ g 0 ≠ g 9 ∧ g 1 ≠ g 3 ∧ g 1 ≠ g 8 ∧
    g 2 ≠ g 4 ∧ g 2 ≠ g 6 ∧ g 2 ≠ g 8 ∧ g 3 ≠ g 5 ∧ g 3 ≠ g 7 ∧
    g 4 ≠ g 5 ∧ g 4 ≠ g 8 ∧ g 4 ≠ g 9 ∧ g 5 ≠ g 7 ∧ g 5 ≠ g 8 ∧
    g 5 ≠ g 9 ∧ g 6 ≠ g 7 ∧ g 6 ≠ g 9 := by
  decide +kernel

end PEqualNP.Outside.L_lib_26369_aux

theorem PEqualNP.Outside.L_lib_26369 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 6), (0, 9), (1, 3), (1, 8), (2, 4), (2, 6), (2, 8), (3, 5), (3, 7), (4, 5), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9), (6, 7), (6, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  refine PEqualNP.Outside.L_lib_26369_aux.no3col ⟨fun i => col i.val, ?_⟩
  refine ⟨hcol (0, 1) (by decide), ?_⟩
  refine ⟨hcol (0, 6) (by decide), ?_⟩
  refine ⟨hcol (0, 9) (by decide), ?_⟩
  refine ⟨hcol (1, 3) (by decide), ?_⟩
  refine ⟨hcol (1, 8) (by decide), ?_⟩
  refine ⟨hcol (2, 4) (by decide), ?_⟩
  refine ⟨hcol (2, 6) (by decide), ?_⟩
  refine ⟨hcol (2, 8) (by decide), ?_⟩
  refine ⟨hcol (3, 5) (by decide), ?_⟩
  refine ⟨hcol (3, 7) (by decide), ?_⟩
  refine ⟨hcol (4, 5) (by decide), ?_⟩
  refine ⟨hcol (4, 8) (by decide), ?_⟩
  refine ⟨hcol (4, 9) (by decide), ?_⟩
  refine ⟨hcol (5, 7) (by decide), ?_⟩
  refine ⟨hcol (5, 8) (by decide), ?_⟩
  refine ⟨hcol (5, 9) (by decide), ?_⟩
  refine ⟨hcol (6, 7) (by decide), ?_⟩
  exact hcol (6, 9) (by decide)