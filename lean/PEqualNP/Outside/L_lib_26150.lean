import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26150 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] →
  ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E h
  subst E
  let col (v : ℕ) : Fin 3 := if v = 2 then 1 else if v = 3 then 2 else 0
  refine ⟨col, ?_⟩
  change ∀ e ∈ ([(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (ℕ × ℕ)), _
  simp [col]
