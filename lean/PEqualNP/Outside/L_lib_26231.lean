import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26231

theorem third : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c = d := by
  decide

theorem core (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Fin 3)
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) (h03 : c0 ≠ c3) (h13 : c1 ≠ c3)
    (h04 : c0 ≠ c4) (h14 : c1 ≠ c4) (h05 : c0 ≠ c5) (h25 : c2 ≠ c5) (h06 : c0 ≠ c6)
    (h26 : c2 ≠ c6) (h37 : c3 ≠ c7) (h57 : c5 ≠ c7) (h48 : c4 ≠ c8) (h68 : c6 ≠ c8)
    (h78 : c7 ≠ c8) : False := by
  have e3 : c2 = c3 := third c0 c1 c2 c3 h01 h02 h12 h03 h13
  have e4 : c2 = c4 := third c0 c1 c2 c4 h01 h02 h12 h04 h14
  have e5 : c1 = c5 := third c0 c2 c1 c5 h02 h01 (Ne.symm h12) h05 h25
  have e6 : c1 = c6 := third c0 c2 c1 c6 h02 h01 (Ne.symm h12) h06 h26
  subst e3 e4 e5 e6
  have e7 : c0 = c7 := third c2 c1 c0 c7 (Ne.symm h12) (Ne.symm h02) (Ne.symm h01) h37 h57
  have e8 : c0 = c8 := third c2 c1 c0 c8 (Ne.symm h12) (Ne.symm h02) (Ne.symm h01) h48 h68
  exact h78 (e7.symm.trans e8)

end PEqualNP.Outside.L_lib_26231

theorem PEqualNP.Outside.L_lib_26231 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (2, 5), (2, 6), (3, 7), (4, 8), (5, 7), (6, 8), (7, 8)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro E rfl ⟨col, h⟩
  simp only [List.mem_cons, List.not_mem_nil, forall_eq_or_imp] at h
  obtain ⟨h01, h02, h03, h04, h05, h06, h12, h13, h14, h25, h26, h37, h48, h57, h68, h78, -⟩ := h
  exact PEqualNP.Outside.L_lib_26231.core (col 0) (col 1) (col 2) (col 3) (col 4) (col 5)
    (col 6) (col 7) (col 8) h01 h02 h12 h03 h13 h04 h14 h05 h25 h06 h26 h37 h57 h48 h68 h78
