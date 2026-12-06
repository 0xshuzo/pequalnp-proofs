import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26377_aux

theorem third {a b c x : Fin 3} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (xa : x ≠ a) (xb : x ≠ b) : x = c := by
  by_contra xc
  have neq (i j : Fin 3) (h : i ≠ j) : i.val ≠ j.val := fun e => h (Fin.ext e)
  have hab := neq a b ab
  have hac := neq a c ac
  have hbc := neq b c bc
  have hxa := neq x a xa
  have hxb := neq x b xb
  have hxc := neq x c xc
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hx := x.isLt
  omega

end PEqualNP.Outside.L_lib_26377_aux

theorem PEqualNP.Outside.L_lib_26377 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 3), (0, 9), (1, 4), (1, 9), (2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 7), (3, 9), (4, 6), (4, 8), (5, 7), (6, 8)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro E rfl ⟨col, proper⟩
  have c1 : col 1 = col 3 :=
    L_lib_26377_aux.third (proper (0, 9) (by decide)) (proper (0, 3) (by decide))
      (proper (3, 9) (by decide)).symm (proper (0, 1) (by decide)).symm (proper (1, 9) (by decide))
  have c2 : col 2 = col 3 :=
    L_lib_26377_aux.third (proper (5, 7) (by decide)) (proper (3, 5) (by decide)).symm
      (proper (3, 7) (by decide)).symm (proper (2, 5) (by decide)) (proper (2, 7) (by decide))
  have c4 : col 4 = col 2 :=
    L_lib_26377_aux.third (proper (6, 8) (by decide)) (proper (2, 6) (by decide)).symm
      (proper (2, 8) (by decide)).symm (proper (4, 6) (by decide)) (proper (4, 8) (by decide))
  exact proper (1, 4) (by decide) (c1.trans (c4.trans c2).symm)
