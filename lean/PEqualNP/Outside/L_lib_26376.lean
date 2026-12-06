import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26376_aux

theorem third : ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by
  decide +kernel

end PEqualNP.Outside.L_lib_26376_aux

theorem PEqualNP.Outside.L_lib_26376 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 3), (0, 9), (1, 4), (1, 9), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 5), (3, 7), (4, 6), (4, 8), (5, 7), (6, 8)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  rintro ⟨col,h⟩
  have e32 := L_lib_26376_aux.third (col 5) (col 7) (col 3) (col 2)
    (h (5,7) (by decide)) (h (3,5) (by decide)) (h (3,7) (by decide))
    (h (2,5) (by decide)) (h (2,7) (by decide))
  have e42 := L_lib_26376_aux.third (col 6) (col 8) (col 4) (col 2)
    (h (6,8) (by decide)) (h (4,6) (by decide)) (h (4,8) (by decide))
    (h (2,6) (by decide)) (h (2,8) (by decide))
  have h02 : col 0 ≠ col 2 := fun e => h (0,3) (by decide) (e.trans e32.symm)
  have h12 : col 1 ≠ col 2 := fun e => h (1,4) (by decide) (e.trans e42.symm)
  exact h (0,1) (by decide) (L_lib_26376_aux.third (col 2) (col 9) (col 0) (col 1)
    (h (2,9) (by decide)) h02 (h (0,9) (by decide)) h12 (h (1,9) (by decide)))
