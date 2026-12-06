import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27201_aux

theorem perm3 (x y : Fin 3) (h : x ≠ y) :
    ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ σ x = 0 ∧ σ y = 1 := by
  revert x y
  decide

def L : List (ℕ × ℕ) := [(0, 7), (0, 12), (0, 14), (0, 20), (1, 3), (1, 12), (1, 14), (1, 15), (2, 3), (2, 10), (2, 13), (3, 18), (4, 10), (4, 11), (4, 19), (5, 8), (5, 12), (5, 17), (5, 20), (6, 9), (6, 10), (6, 16), (7, 9), (7, 18), (8, 15), (8, 17), (8, 20), (9, 10), (9, 13), (9, 15), (9, 16), (9, 20), (11, 16), (11, 19), (12, 17), (13, 19), (14, 18), (15, 17)]

set_option maxHeartbeats 0 in
theorem main_aux : ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ L, col e.1 ≠ col e.2 := by
  rintro ⟨col, h⟩
  obtain ⟨σ, hσ, h0, h1⟩ := perm3 (col 9) (col 10) ((h (9, 10) (by decide)))
  have ha : (σ ∘ col) 9 = 0 := h0
  have hb : (σ ∘ col) 10 = 1 := h1
  have e0 : (σ ∘ col) 0 ≠ (σ ∘ col) 7 := fun hne => h (0, 7) (by decide) (hσ hne)
  have e1 : (σ ∘ col) 0 ≠ (σ ∘ col) 12 := fun hne => h (0, 12) (by decide) (hσ hne)
  have e2 : (σ ∘ col) 0 ≠ (σ ∘ col) 14 := fun hne => h (0, 14) (by decide) (hσ hne)
  have e3 : (σ ∘ col) 0 ≠ (σ ∘ col) 20 := fun hne => h (0, 20) (by decide) (hσ hne)
  have e4 : (σ ∘ col) 1 ≠ (σ ∘ col) 3 := fun hne => h (1, 3) (by decide) (hσ hne)
  have e5 : (σ ∘ col) 1 ≠ (σ ∘ col) 12 := fun hne => h (1, 12) (by decide) (hσ hne)
  have e6 : (σ ∘ col) 1 ≠ (σ ∘ col) 14 := fun hne => h (1, 14) (by decide) (hσ hne)
  have e7 : (σ ∘ col) 1 ≠ (σ ∘ col) 15 := fun hne => h (1, 15) (by decide) (hσ hne)
  have e8 : (σ ∘ col) 2 ≠ (σ ∘ col) 3 := fun hne => h (2, 3) (by decide) (hσ hne)
  have e9 : (σ ∘ col) 2 ≠ (σ ∘ col) 10 := fun hne => h (2, 10) (by decide) (hσ hne)
  have e10 : (σ ∘ col) 2 ≠ (σ ∘ col) 13 := fun hne => h (2, 13) (by decide) (hσ hne)
  have e11 : (σ ∘ col) 3 ≠ (σ ∘ col) 18 := fun hne => h (3, 18) (by decide) (hσ hne)
  have e12 : (σ ∘ col) 4 ≠ (σ ∘ col) 10 := fun hne => h (4, 10) (by decide) (hσ hne)
  have e13 : (σ ∘ col) 4 ≠ (σ ∘ col) 11 := fun hne => h (4, 11) (by decide) (hσ hne)
  have e14 : (σ ∘ col) 4 ≠ (σ ∘ col) 19 := fun hne => h (4, 19) (by decide) (hσ hne)
  have e15 : (σ ∘ col) 5 ≠ (σ ∘ col) 8 := fun hne => h (5, 8) (by decide) (hσ hne)
  have e16 : (σ ∘ col) 5 ≠ (σ ∘ col) 12 := fun hne => h (5, 12) (by decide) (hσ hne)
  have e17 : (σ ∘ col) 5 ≠ (σ ∘ col) 17 := fun hne => h (5, 17) (by decide) (hσ hne)
  have e18 : (σ ∘ col) 5 ≠ (σ ∘ col) 20 := fun hne => h (5, 20) (by decide) (hσ hne)
  have e19 : (σ ∘ col) 6 ≠ (σ ∘ col) 9 := fun hne => h (6, 9) (by decide) (hσ hne)
  have e20 : (σ ∘ col) 6 ≠ (σ ∘ col) 10 := fun hne => h (6, 10) (by decide) (hσ hne)
  have e21 : (σ ∘ col) 6 ≠ (σ ∘ col) 16 := fun hne => h (6, 16) (by decide) (hσ hne)
  have e22 : (σ ∘ col) 7 ≠ (σ ∘ col) 9 := fun hne => h (7, 9) (by decide) (hσ hne)
  have e23 : (σ ∘ col) 7 ≠ (σ ∘ col) 18 := fun hne => h (7, 18) (by decide) (hσ hne)
  have e24 : (σ ∘ col) 8 ≠ (σ ∘ col) 15 := fun hne => h (8, 15) (by decide) (hσ hne)
  have e25 : (σ ∘ col) 8 ≠ (σ ∘ col) 17 := fun hne => h (8, 17) (by decide) (hσ hne)
  have e26 : (σ ∘ col) 8 ≠ (σ ∘ col) 20 := fun hne => h (8, 20) (by decide) (hσ hne)
  have e27 : (σ ∘ col) 9 ≠ (σ ∘ col) 10 := fun hne => h (9, 10) (by decide) (hσ hne)
  have e28 : (σ ∘ col) 9 ≠ (σ ∘ col) 13 := fun hne => h (9, 13) (by decide) (hσ hne)
  have e29 : (σ ∘ col) 9 ≠ (σ ∘ col) 15 := fun hne => h (9, 15) (by decide) (hσ hne)
  have e30 : (σ ∘ col) 9 ≠ (σ ∘ col) 16 := fun hne => h (9, 16) (by decide) (hσ hne)
  have e31 : (σ ∘ col) 9 ≠ (σ ∘ col) 20 := fun hne => h (9, 20) (by decide) (hσ hne)
  have e32 : (σ ∘ col) 11 ≠ (σ ∘ col) 16 := fun hne => h (11, 16) (by decide) (hσ hne)
  have e33 : (σ ∘ col) 11 ≠ (σ ∘ col) 19 := fun hne => h (11, 19) (by decide) (hσ hne)
  have e34 : (σ ∘ col) 12 ≠ (σ ∘ col) 17 := fun hne => h (12, 17) (by decide) (hσ hne)
  have e35 : (σ ∘ col) 13 ≠ (σ ∘ col) 19 := fun hne => h (13, 19) (by decide) (hσ hne)
  have e36 : (σ ∘ col) 14 ≠ (σ ∘ col) 18 := fun hne => h (14, 18) (by decide) (hσ hne)
  have e37 : (σ ∘ col) 15 ≠ (σ ∘ col) 17 := fun hne => h (15, 17) (by decide) (hσ hne)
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
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c5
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
  fin_cases c8
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  fin_cases c20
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
  fin_cases c14
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c5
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
  fin_cases c1
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c5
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
  fin_cases c8
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c0
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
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
  try simp at *
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c5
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

end PEqualNP.Outside.L_lib_27201_aux

theorem PEqualNP.Outside.L_lib_27201 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 7), (0, 12), (0, 14), (0, 20), (1, 3), (1, 12), (1, 14), (1, 15), (2, 3), (2, 10), (2, 13), (3, 18), (4, 10), (4, 11), (4, 19), (5, 8), (5, 12), (5, 17), (5, 20), (6, 9), (6, 10), (6, 16), (7, 9), (7, 18), (8, 15), (8, 17), (8, 20), (9, 10), (9, 13), (9, 15), (9, 16), (9, 20), (11, 16), (11, 19), (12, 17), (13, 19), (14, 18), (15, 17)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27201_aux.main_aux

