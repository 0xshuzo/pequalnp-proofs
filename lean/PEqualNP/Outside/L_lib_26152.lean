import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26152_aux

lemma wheel : ∀ c : Fin 6 → Fin 3,
    ¬ (c 0 ≠ c 1 ∧ c 0 ≠ c 4 ∧ c 0 ≠ c 5 ∧ c 1 ≠ c 2 ∧ c 1 ≠ c 5 ∧
      c 2 ≠ c 3 ∧ c 2 ≠ c 5 ∧ c 3 ≠ c 4 ∧ c 3 ≠ c 5 ∧ c 4 ≠ c 5) := by
  decide +kernel

end PEqualNP.Outside.L_lib_26152_aux

theorem PEqualNP.Outside.L_lib_26152 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 4), (0, 5), (1, 2), (1, 5), (2, 3), (2, 5), (3, 4), (3, 5), (4, 5)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro E rfl ⟨col,h⟩
  apply L_lib_26152_aux.wheel (fun i => col i.val)
  exact ⟨h (0,1) (by simp),h (0,4) (by simp),h (0,5) (by simp),
    h (1,2) (by simp),h (1,5) (by simp),h (2,3) (by simp),h (2,5) (by simp),
    h (3,4) (by simp),h (3,5) (by simp),h (4,5) (by simp)⟩
