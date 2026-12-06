import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27205_aux

theorem perm3 (x y : Fin 3) (h : x ≠ y) :
    ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ σ x = 0 ∧ σ y = 1 := by
  revert x y
  decide

def L : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 7), (0, 20), (1, 7), (1, 12), (1, 20), (2, 7), (2, 9), (2, 13), (3, 6), (3, 9), (3, 13), (3, 19), (4, 6), (4, 11), (4, 19), (5, 11), (5, 16), (6, 8), (6, 14), (7, 12), (8, 10), (8, 11), (9, 12), (9, 14), (10, 14), (10, 15), (10, 18), (11, 16), (11, 18), (12, 17), (13, 15), (13, 20), (14, 17), (15, 17), (15, 19), (17, 20), (18, 19)]

set_option maxHeartbeats 0 in
theorem main_aux : ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ L, col e.1 ≠ col e.2 := by
  rintro ⟨col, h⟩
  obtain ⟨σ, hσ, h0, h1⟩ := perm3 (col 11) (col 4) (Ne.symm (h (4, 11) (by decide)))
  have ha : (σ ∘ col) 11 = 0 := h0
  have hb : (σ ∘ col) 4 = 1 := h1
  have e0 : (σ ∘ col) 0 ≠ (σ ∘ col) 1 := fun hne => h (0, 1) (by decide) (hσ hne)
  have e1 : (σ ∘ col) 0 ≠ (σ ∘ col) 2 := fun hne => h (0, 2) (by decide) (hσ hne)
  have e2 : (σ ∘ col) 0 ≠ (σ ∘ col) 7 := fun hne => h (0, 7) (by decide) (hσ hne)
  have e3 : (σ ∘ col) 0 ≠ (σ ∘ col) 20 := fun hne => h (0, 20) (by decide) (hσ hne)
  have e4 : (σ ∘ col) 1 ≠ (σ ∘ col) 7 := fun hne => h (1, 7) (by decide) (hσ hne)
  have e5 : (σ ∘ col) 1 ≠ (σ ∘ col) 12 := fun hne => h (1, 12) (by decide) (hσ hne)
  have e6 : (σ ∘ col) 1 ≠ (σ ∘ col) 20 := fun hne => h (1, 20) (by decide) (hσ hne)
  have e7 : (σ ∘ col) 2 ≠ (σ ∘ col) 7 := fun hne => h (2, 7) (by decide) (hσ hne)
  have e8 : (σ ∘ col) 2 ≠ (σ ∘ col) 9 := fun hne => h (2, 9) (by decide) (hσ hne)
  have e9 : (σ ∘ col) 2 ≠ (σ ∘ col) 13 := fun hne => h (2, 13) (by decide) (hσ hne)
  have e10 : (σ ∘ col) 3 ≠ (σ ∘ col) 6 := fun hne => h (3, 6) (by decide) (hσ hne)
  have e11 : (σ ∘ col) 3 ≠ (σ ∘ col) 9 := fun hne => h (3, 9) (by decide) (hσ hne)
  have e12 : (σ ∘ col) 3 ≠ (σ ∘ col) 13 := fun hne => h (3, 13) (by decide) (hσ hne)
  have e13 : (σ ∘ col) 3 ≠ (σ ∘ col) 19 := fun hne => h (3, 19) (by decide) (hσ hne)
  have e14 : (σ ∘ col) 4 ≠ (σ ∘ col) 6 := fun hne => h (4, 6) (by decide) (hσ hne)
  have e15 : (σ ∘ col) 4 ≠ (σ ∘ col) 11 := fun hne => h (4, 11) (by decide) (hσ hne)
  have e16 : (σ ∘ col) 4 ≠ (σ ∘ col) 19 := fun hne => h (4, 19) (by decide) (hσ hne)
  have e17 : (σ ∘ col) 5 ≠ (σ ∘ col) 11 := fun hne => h (5, 11) (by decide) (hσ hne)
  have e18 : (σ ∘ col) 5 ≠ (σ ∘ col) 16 := fun hne => h (5, 16) (by decide) (hσ hne)
  have e19 : (σ ∘ col) 6 ≠ (σ ∘ col) 8 := fun hne => h (6, 8) (by decide) (hσ hne)
  have e20 : (σ ∘ col) 6 ≠ (σ ∘ col) 14 := fun hne => h (6, 14) (by decide) (hσ hne)
  have e21 : (σ ∘ col) 7 ≠ (σ ∘ col) 12 := fun hne => h (7, 12) (by decide) (hσ hne)
  have e22 : (σ ∘ col) 8 ≠ (σ ∘ col) 10 := fun hne => h (8, 10) (by decide) (hσ hne)
  have e23 : (σ ∘ col) 8 ≠ (σ ∘ col) 11 := fun hne => h (8, 11) (by decide) (hσ hne)
  have e24 : (σ ∘ col) 9 ≠ (σ ∘ col) 12 := fun hne => h (9, 12) (by decide) (hσ hne)
  have e25 : (σ ∘ col) 9 ≠ (σ ∘ col) 14 := fun hne => h (9, 14) (by decide) (hσ hne)
  have e26 : (σ ∘ col) 10 ≠ (σ ∘ col) 14 := fun hne => h (10, 14) (by decide) (hσ hne)
  have e27 : (σ ∘ col) 10 ≠ (σ ∘ col) 15 := fun hne => h (10, 15) (by decide) (hσ hne)
  have e28 : (σ ∘ col) 10 ≠ (σ ∘ col) 18 := fun hne => h (10, 18) (by decide) (hσ hne)
  have e29 : (σ ∘ col) 11 ≠ (σ ∘ col) 16 := fun hne => h (11, 16) (by decide) (hσ hne)
  have e30 : (σ ∘ col) 11 ≠ (σ ∘ col) 18 := fun hne => h (11, 18) (by decide) (hσ hne)
  have e31 : (σ ∘ col) 12 ≠ (σ ∘ col) 17 := fun hne => h (12, 17) (by decide) (hσ hne)
  have e32 : (σ ∘ col) 13 ≠ (σ ∘ col) 15 := fun hne => h (13, 15) (by decide) (hσ hne)
  have e33 : (σ ∘ col) 13 ≠ (σ ∘ col) 20 := fun hne => h (13, 20) (by decide) (hσ hne)
  have e34 : (σ ∘ col) 14 ≠ (σ ∘ col) 17 := fun hne => h (14, 17) (by decide) (hσ hne)
  have e35 : (σ ∘ col) 15 ≠ (σ ∘ col) 17 := fun hne => h (15, 17) (by decide) (hσ hne)
  have e36 : (σ ∘ col) 15 ≠ (σ ∘ col) 19 := fun hne => h (15, 19) (by decide) (hσ hne)
  have e37 : (σ ∘ col) 17 ≠ (σ ∘ col) 20 := fun hne => h (17, 20) (by decide) (hσ hne)
  have e38 : (σ ∘ col) 18 ≠ (σ ∘ col) 19 := fun hne => h (18, 19) (by decide) (hσ hne)
  clear h h0 h1
  generalize σ ∘ col = d at *
  generalize d 0 = c0 at *
  generalize d 1 = c1 at *
  generalize d 2 = c2 at *
  generalize d 3 = c3 at *
  generalize d 4 = c4 at *
  generalize d 5 = c5 at *
  generalize d 6 = c6 at *
  generalize d 7 = c7 at *
  generalize d 8 = c8 at *
  generalize d 9 = c9 at *
  generalize d 10 = c10 at *
  generalize d 11 = c11 at *
  generalize d 12 = c12 at *
  generalize d 13 = c13 at *
  generalize d 14 = c14 at *
  generalize d 15 = c15 at *
  generalize d 16 = c16 at *
  generalize d 17 = c17 at *
  generalize d 18 = c18 at *
  generalize d 19 = c19 at *
  generalize d 20 = c20 at *
  subst ha hb
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c0
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  fin_cases c0
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c0
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c0
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  fin_cases c9
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  fin_cases c0
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c0
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c0
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c0
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c0
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c0
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c0
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c0
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c0
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  fin_cases c0
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c0
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c0
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *

end PEqualNP.Outside.L_lib_27205_aux

theorem PEqualNP.Outside.L_lib_27205 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 2), (0, 7), (0, 20), (1, 7), (1, 12), (1, 20), (2, 7), (2, 9), (2, 13), (3, 6), (3, 9), (3, 13), (3, 19), (4, 6), (4, 11), (4, 19), (5, 11), (5, 16), (6, 8), (6, 14), (7, 12), (8, 10), (8, 11), (9, 12), (9, 14), (10, 14), (10, 15), (10, 18), (11, 16), (11, 18), (12, 17), (13, 15), (13, 20), (14, 17), (15, 17), (15, 19), (17, 20), (18, 19)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27205_aux.main_aux

