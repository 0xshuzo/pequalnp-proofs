import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26307

theorem piv1 : ∀ (x y z w : Fin 3), x ≠ y → x ≠ z → y ≠ z → x ≠ w → z ≠ w → y = w := by decide

theorem piv2 : ∀ (x y z w : Fin 3), x ≠ y → x ≠ z → y ≠ z → x ≠ w → y ≠ w → z = w := by decide

theorem two : ∀ (a b c d : Fin 3), a ≠ b → b ≠ c → b ≠ d → c ≠ d → a = c ∨ a = d := by decide

theorem excl3 (a b c d : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  rcases two d a b c (Ne.symm had) hab hac hbc with h | h
  · exact absurd h (Ne.symm hbd)
  · exact absurd h (Ne.symm hcd)

end PEqualNP.Outside.L_lib_26307

theorem PEqualNP.Outside.L_lib_26307 : ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 6), (0, 8), (1, 2), (1, 3), (1, 4), (1, 6), (1, 7), (2, 3), (2, 5), (2, 7), (2, 9), (3, 9), (4, 7), (4, 8), (5, 6), (5, 9), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have e01 : col 0 ≠ col 1 := hcol (0, 1) (by simp)
  have e06 : col 0 ≠ col 6 := hcol (0, 6) (by simp)
  have e08 : col 0 ≠ col 8 := hcol (0, 8) (by simp)
  have e12 : col 1 ≠ col 2 := hcol (1, 2) (by simp)
  have e13 : col 1 ≠ col 3 := hcol (1, 3) (by simp)
  have e14 : col 1 ≠ col 4 := hcol (1, 4) (by simp)
  have e16 : col 1 ≠ col 6 := hcol (1, 6) (by simp)
  have e17 : col 1 ≠ col 7 := hcol (1, 7) (by simp)
  have e23 : col 2 ≠ col 3 := hcol (2, 3) (by simp)
  have e25 : col 2 ≠ col 5 := hcol (2, 5) (by simp)
  have e27 : col 2 ≠ col 7 := hcol (2, 7) (by simp)
  have e29 : col 2 ≠ col 9 := hcol (2, 9) (by simp)
  have e39 : col 3 ≠ col 9 := hcol (3, 9) (by simp)
  have e47 : col 4 ≠ col 7 := hcol (4, 7) (by simp)
  have e48 : col 4 ≠ col 8 := hcol (4, 8) (by simp)
  have e56 : col 5 ≠ col 6 := hcol (5, 6) (by simp)
  have e59 : col 5 ≠ col 9 := hcol (5, 9) (by simp)
  have e89 : col 8 ≠ col 9 := hcol (8, 9) (by simp)
  have h24 : col 2 = col 4 := PEqualNP.Outside.L_lib_26307.piv1 (col 1) (col 2) (col 7) (col 4) e12 e17 e27 e14 (Ne.symm e47)
  have h37 : col 3 = col 7 := PEqualNP.Outside.L_lib_26307.piv2 (col 1) (col 2) (col 3) (col 7) e12 e13 e23 e17 e27
  rw [h37] at e39

  rcases PEqualNP.Outside.L_lib_26307.two (col 0) (col 1) (col 2) (col 7) e01 e12 e17 e27 with h0 | h0
  ·
    rw [h0] at e06 e08
    have h6 : col 6 = col 7 := by
      rcases PEqualNP.Outside.L_lib_26307.two (col 6) (col 1) (col 2) (col 7) (Ne.symm e16) e12 e17 e27 with h | h
      · exact absurd h.symm e06
      · exact h
    have h8 : col 8 = col 1 ∨ col 8 = col 7 :=
      PEqualNP.Outside.L_lib_26307.two (col 8) (col 2) (col 1) (col 7) (Ne.symm e08) (Ne.symm e12) e27 e17
    rw [h6] at e56
    rcases h8 with h8 | h8
    ·
      rw [h8] at e89
      have h9 : col 9 = col 1 := by
        rcases PEqualNP.Outside.L_lib_26307.two (col 9) (col 2) (col 7) (col 1) (Ne.symm e29) e27 (Ne.symm e12) (Ne.symm e17) with h | h
        · exact absurd h.symm e39
        · exact h
      rw [h9] at e59
      exact PEqualNP.Outside.L_lib_26307.excl3 (col 5) (col 2) (col 7) (col 1) (Ne.symm e25) e56 e59 e27 (Ne.symm e12) (Ne.symm e17)
    ·
      rw [h8] at e89
      have h9 : col 9 = col 1 := by
        rcases PEqualNP.Outside.L_lib_26307.two (col 9) (col 2) (col 7) (col 1) (Ne.symm e29) e27 (Ne.symm e12) (Ne.symm e17) with h | h
        · exact absurd h.symm e89
        · exact h
      rw [h9] at e59
      exact PEqualNP.Outside.L_lib_26307.excl3 (col 5) (col 2) (col 7) (col 1) (Ne.symm e25) e56 e59 e27 (Ne.symm e12) (Ne.symm e17)
  ·
    rw [h0] at e06 e08
    have h6 : col 6 = col 2 := by
      rcases PEqualNP.Outside.L_lib_26307.two (col 6) (col 1) (col 7) (col 2) (Ne.symm e16) e17 e12 (Ne.symm e27) with h | h
      · exact absurd h.symm e06
      · exact h
    have h8 : col 8 = col 1 := by
      rw [← h24] at e48
      rcases PEqualNP.Outside.L_lib_26307.two (col 8) (col 7) (col 2) (col 1) (Ne.symm e08) (Ne.symm e27) (Ne.symm e17) (Ne.symm e12) with h | h
      · exact absurd h.symm e48
      · exact h
    rw [h8] at e89
    exact PEqualNP.Outside.L_lib_26307.excl3 (col 9) (col 1) (col 2) (col 7) (Ne.symm e89) (Ne.symm e29) (Ne.symm e39) e12 e17 e27
