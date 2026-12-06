import Mathlib.Tactic
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26172 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 5), (0, 7), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4), (2, 6), (2, 7), (3, 7), (4, 6), (5, 6), (5, 7), (6, 7)] →
  ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  refine ⟨fun n => match n with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 0
    | 4 => 1
    | 5 => 2
    | 6 => 0
    | 7 => 1
    | _ => 0, ?_⟩
  decide
