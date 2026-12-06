import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26407_aux

theorem perm3 (x y : Fin 3) (h : x ≠ y) :
    ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ σ x = 0 ∧ σ y = 1 := by
  revert x y
  decide

def L : List (ℕ × ℕ) := [(3, 28), (17, 21), (9, 17), (0, 13), (12, 26), (14, 23), (2, 29), (3, 13), (17, 30), (6, 12), (17, 31), (27, 31), (14, 21), (17, 18), (28, 30), (7, 25), (22, 24), (4, 17), (25, 31), (2, 4), (2, 8), (20, 24), (23, 25), (5, 19), (20, 32), (5, 10), (6, 8), (22, 23), (5, 26), (15, 24), (1, 12), (7, 22), (14, 29), (12, 19), (6, 33), (10, 24), (3, 33), (0, 18), (11, 13), (11, 27), (15, 32), (21, 25), (1, 33), (7, 27), (4, 14), (5, 22), (18, 32), (10, 17), (17, 20), (3, 8), (16, 17), (16, 28), (6, 29), (17, 26), (0, 9), (11, 15), (19, 23), (19, 29), (1, 17), (13, 32), (7, 15), (0, 8), (16, 27), (2, 9), (11, 28), (30, 33)]

set_option maxHeartbeats 0 in
theorem main_aux : ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ L, col e.1 ≠ col e.2 := by
  rintro ⟨col, h⟩
  obtain ⟨σ, hσ, h0, h1⟩ := perm3 (col 17) (col 1) (Ne.symm (h (1, 17) (by decide)))
  have ha : (σ ∘ col) 17 = 0 := h0
  have hb : (σ ∘ col) 1 = 1 := h1
  have e0 : (σ ∘ col) 3 ≠ (σ ∘ col) 28 := fun hne => h (3, 28) (by decide) (hσ hne)
  have e1 : (σ ∘ col) 17 ≠ (σ ∘ col) 21 := fun hne => h (17, 21) (by decide) (hσ hne)
  have e2 : (σ ∘ col) 9 ≠ (σ ∘ col) 17 := fun hne => h (9, 17) (by decide) (hσ hne)
  have e3 : (σ ∘ col) 0 ≠ (σ ∘ col) 13 := fun hne => h (0, 13) (by decide) (hσ hne)
  have e4 : (σ ∘ col) 12 ≠ (σ ∘ col) 26 := fun hne => h (12, 26) (by decide) (hσ hne)
  have e5 : (σ ∘ col) 14 ≠ (σ ∘ col) 23 := fun hne => h (14, 23) (by decide) (hσ hne)
  have e6 : (σ ∘ col) 2 ≠ (σ ∘ col) 29 := fun hne => h (2, 29) (by decide) (hσ hne)
  have e7 : (σ ∘ col) 3 ≠ (σ ∘ col) 13 := fun hne => h (3, 13) (by decide) (hσ hne)
  have e8 : (σ ∘ col) 17 ≠ (σ ∘ col) 30 := fun hne => h (17, 30) (by decide) (hσ hne)
  have e9 : (σ ∘ col) 6 ≠ (σ ∘ col) 12 := fun hne => h (6, 12) (by decide) (hσ hne)
  have e10 : (σ ∘ col) 17 ≠ (σ ∘ col) 31 := fun hne => h (17, 31) (by decide) (hσ hne)
  have e11 : (σ ∘ col) 27 ≠ (σ ∘ col) 31 := fun hne => h (27, 31) (by decide) (hσ hne)
  have e12 : (σ ∘ col) 14 ≠ (σ ∘ col) 21 := fun hne => h (14, 21) (by decide) (hσ hne)
  have e13 : (σ ∘ col) 17 ≠ (σ ∘ col) 18 := fun hne => h (17, 18) (by decide) (hσ hne)
  have e14 : (σ ∘ col) 28 ≠ (σ ∘ col) 30 := fun hne => h (28, 30) (by decide) (hσ hne)
  have e15 : (σ ∘ col) 7 ≠ (σ ∘ col) 25 := fun hne => h (7, 25) (by decide) (hσ hne)
  have e16 : (σ ∘ col) 22 ≠ (σ ∘ col) 24 := fun hne => h (22, 24) (by decide) (hσ hne)
  have e17 : (σ ∘ col) 4 ≠ (σ ∘ col) 17 := fun hne => h (4, 17) (by decide) (hσ hne)
  have e18 : (σ ∘ col) 25 ≠ (σ ∘ col) 31 := fun hne => h (25, 31) (by decide) (hσ hne)
  have e19 : (σ ∘ col) 2 ≠ (σ ∘ col) 4 := fun hne => h (2, 4) (by decide) (hσ hne)
  have e20 : (σ ∘ col) 2 ≠ (σ ∘ col) 8 := fun hne => h (2, 8) (by decide) (hσ hne)
  have e21 : (σ ∘ col) 20 ≠ (σ ∘ col) 24 := fun hne => h (20, 24) (by decide) (hσ hne)
  have e22 : (σ ∘ col) 23 ≠ (σ ∘ col) 25 := fun hne => h (23, 25) (by decide) (hσ hne)
  have e23 : (σ ∘ col) 5 ≠ (σ ∘ col) 19 := fun hne => h (5, 19) (by decide) (hσ hne)
  have e24 : (σ ∘ col) 20 ≠ (σ ∘ col) 32 := fun hne => h (20, 32) (by decide) (hσ hne)
  have e25 : (σ ∘ col) 5 ≠ (σ ∘ col) 10 := fun hne => h (5, 10) (by decide) (hσ hne)
  have e26 : (σ ∘ col) 6 ≠ (σ ∘ col) 8 := fun hne => h (6, 8) (by decide) (hσ hne)
  have e27 : (σ ∘ col) 22 ≠ (σ ∘ col) 23 := fun hne => h (22, 23) (by decide) (hσ hne)
  have e28 : (σ ∘ col) 5 ≠ (σ ∘ col) 26 := fun hne => h (5, 26) (by decide) (hσ hne)
  have e29 : (σ ∘ col) 15 ≠ (σ ∘ col) 24 := fun hne => h (15, 24) (by decide) (hσ hne)
  have e30 : (σ ∘ col) 1 ≠ (σ ∘ col) 12 := fun hne => h (1, 12) (by decide) (hσ hne)
  have e31 : (σ ∘ col) 7 ≠ (σ ∘ col) 22 := fun hne => h (7, 22) (by decide) (hσ hne)
  have e32 : (σ ∘ col) 14 ≠ (σ ∘ col) 29 := fun hne => h (14, 29) (by decide) (hσ hne)
  have e33 : (σ ∘ col) 12 ≠ (σ ∘ col) 19 := fun hne => h (12, 19) (by decide) (hσ hne)
  have e34 : (σ ∘ col) 6 ≠ (σ ∘ col) 33 := fun hne => h (6, 33) (by decide) (hσ hne)
  have e35 : (σ ∘ col) 10 ≠ (σ ∘ col) 24 := fun hne => h (10, 24) (by decide) (hσ hne)
  have e36 : (σ ∘ col) 3 ≠ (σ ∘ col) 33 := fun hne => h (3, 33) (by decide) (hσ hne)
  have e37 : (σ ∘ col) 0 ≠ (σ ∘ col) 18 := fun hne => h (0, 18) (by decide) (hσ hne)
  have e38 : (σ ∘ col) 11 ≠ (σ ∘ col) 13 := fun hne => h (11, 13) (by decide) (hσ hne)
  have e39 : (σ ∘ col) 11 ≠ (σ ∘ col) 27 := fun hne => h (11, 27) (by decide) (hσ hne)
  have e40 : (σ ∘ col) 15 ≠ (σ ∘ col) 32 := fun hne => h (15, 32) (by decide) (hσ hne)
  have e41 : (σ ∘ col) 21 ≠ (σ ∘ col) 25 := fun hne => h (21, 25) (by decide) (hσ hne)
  have e42 : (σ ∘ col) 1 ≠ (σ ∘ col) 33 := fun hne => h (1, 33) (by decide) (hσ hne)
  have e43 : (σ ∘ col) 7 ≠ (σ ∘ col) 27 := fun hne => h (7, 27) (by decide) (hσ hne)
  have e44 : (σ ∘ col) 4 ≠ (σ ∘ col) 14 := fun hne => h (4, 14) (by decide) (hσ hne)
  have e45 : (σ ∘ col) 5 ≠ (σ ∘ col) 22 := fun hne => h (5, 22) (by decide) (hσ hne)
  have e46 : (σ ∘ col) 18 ≠ (σ ∘ col) 32 := fun hne => h (18, 32) (by decide) (hσ hne)
  have e47 : (σ ∘ col) 10 ≠ (σ ∘ col) 17 := fun hne => h (10, 17) (by decide) (hσ hne)
  have e48 : (σ ∘ col) 17 ≠ (σ ∘ col) 20 := fun hne => h (17, 20) (by decide) (hσ hne)
  have e49 : (σ ∘ col) 3 ≠ (σ ∘ col) 8 := fun hne => h (3, 8) (by decide) (hσ hne)
  have e50 : (σ ∘ col) 16 ≠ (σ ∘ col) 17 := fun hne => h (16, 17) (by decide) (hσ hne)
  have e51 : (σ ∘ col) 16 ≠ (σ ∘ col) 28 := fun hne => h (16, 28) (by decide) (hσ hne)
  have e52 : (σ ∘ col) 6 ≠ (σ ∘ col) 29 := fun hne => h (6, 29) (by decide) (hσ hne)
  have e53 : (σ ∘ col) 17 ≠ (σ ∘ col) 26 := fun hne => h (17, 26) (by decide) (hσ hne)
  have e54 : (σ ∘ col) 0 ≠ (σ ∘ col) 9 := fun hne => h (0, 9) (by decide) (hσ hne)
  have e55 : (σ ∘ col) 11 ≠ (σ ∘ col) 15 := fun hne => h (11, 15) (by decide) (hσ hne)
  have e56 : (σ ∘ col) 19 ≠ (σ ∘ col) 23 := fun hne => h (19, 23) (by decide) (hσ hne)
  have e57 : (σ ∘ col) 19 ≠ (σ ∘ col) 29 := fun hne => h (19, 29) (by decide) (hσ hne)
  have e58 : (σ ∘ col) 1 ≠ (σ ∘ col) 17 := fun hne => h (1, 17) (by decide) (hσ hne)
  have e59 : (σ ∘ col) 13 ≠ (σ ∘ col) 32 := fun hne => h (13, 32) (by decide) (hσ hne)
  have e60 : (σ ∘ col) 7 ≠ (σ ∘ col) 15 := fun hne => h (7, 15) (by decide) (hσ hne)
  have e61 : (σ ∘ col) 0 ≠ (σ ∘ col) 8 := fun hne => h (0, 8) (by decide) (hσ hne)
  have e62 : (σ ∘ col) 16 ≠ (σ ∘ col) 27 := fun hne => h (16, 27) (by decide) (hσ hne)
  have e63 : (σ ∘ col) 2 ≠ (σ ∘ col) 9 := fun hne => h (2, 9) (by decide) (hσ hne)
  have e64 : (σ ∘ col) 11 ≠ (σ ∘ col) 28 := fun hne => h (11, 28) (by decide) (hσ hne)
  have e65 : (σ ∘ col) 30 ≠ (σ ∘ col) 33 := fun hne => h (30, 33) (by decide) (hσ hne)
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
  generalize d 21 = c21 at *
  generalize d 22 = c22 at *
  generalize d 23 = c23 at *
  generalize d 24 = c24 at *
  generalize d 25 = c25 at *
  generalize d 26 = c26 at *
  generalize d 27 = c27 at *
  generalize d 28 = c28 at *
  generalize d 29 = c29 at *
  generalize d 30 = c30 at *
  generalize d 31 = c31 at *
  generalize d 32 = c32 at *
  generalize d 33 = c33 at *
  subst ha hb
  try simp at *
  fin_cases c12
  try simp at *
  fin_cases c6
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c0
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c32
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
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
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
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c15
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
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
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
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c32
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
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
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
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c32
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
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
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c32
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
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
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
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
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
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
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
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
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
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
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
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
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
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c22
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
  fin_cases c28
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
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
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c33
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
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
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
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
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c16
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
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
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
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c16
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
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c2
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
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
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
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
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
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
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c24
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
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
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
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c32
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
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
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
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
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
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c24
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
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c10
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
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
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
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c10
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
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c10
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
  fin_cases c14
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c32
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
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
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
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c10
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
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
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
  fin_cases c27
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c23
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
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
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c11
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
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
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
  fin_cases c27
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c29
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c32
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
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
  fin_cases c24
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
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
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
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
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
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
  fin_cases c23
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c32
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
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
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
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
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
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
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
  fin_cases c24
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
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
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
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
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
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
  fin_cases c29
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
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
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c33
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c0
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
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
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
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
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c32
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
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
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
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c15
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
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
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
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c21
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
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c22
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
  fin_cases c28
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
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
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  fin_cases c0
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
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
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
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
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c21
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
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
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
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c21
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
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c22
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
  fin_cases c14
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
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
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c0
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c25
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
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c32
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
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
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
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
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
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c24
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
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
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
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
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
  fin_cases c14
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c32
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
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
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
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c22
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
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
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
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c25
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
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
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
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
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
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c24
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
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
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
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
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
  fin_cases c14
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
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
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c22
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
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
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
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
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
  try simp at *
  fin_cases c0
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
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
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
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
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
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
  try simp at *
  fin_cases c0
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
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
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c32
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
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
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
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c32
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
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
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
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c32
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
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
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
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c32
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
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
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
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c0
  try simp at *
  try simp at *
  fin_cases c18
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
  fin_cases c24
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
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
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  fin_cases c0
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c3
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
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c0
  try simp at *
  try simp at *
  fin_cases c18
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
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c0
  try simp at *
  try simp at *
  fin_cases c18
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c0
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c32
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
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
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
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c32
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
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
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
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c32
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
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
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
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
  fin_cases c33
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c0
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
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
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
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
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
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
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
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
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c32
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
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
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
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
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
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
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
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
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
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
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
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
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
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c32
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
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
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
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c23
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
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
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
  fin_cases c27
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c23
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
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
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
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
  fin_cases c24
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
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
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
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
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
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
  fin_cases c23
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c32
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
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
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
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c24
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
  try simp at *
  fin_cases c0
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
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
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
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
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c0
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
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
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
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
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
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
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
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
  fin_cases c24
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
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
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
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
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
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
  fin_cases c8
  try simp at *
  fin_cases c0
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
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
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c32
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
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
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
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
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
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c32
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
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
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
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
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
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c0
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c24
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
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c24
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
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c24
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
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c24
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
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c11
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
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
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
  fin_cases c27
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c22
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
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
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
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
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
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
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c29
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
  fin_cases c15
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c13
  try simp at *
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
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

end PEqualNP.Outside.L_lib_26407_aux

theorem PEqualNP.Outside.L_lib_26407 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(3, 28), (17, 21), (9, 17), (0, 13), (12, 26), (14, 23), (2, 29), (3, 13), (17, 30), (6, 12), (17, 31), (27, 31), (14, 21), (17, 18), (28, 30), (7, 25), (22, 24), (4, 17), (25, 31), (2, 4), (2, 8), (20, 24), (23, 25), (5, 19), (20, 32), (5, 10), (6, 8), (22, 23), (5, 26), (15, 24), (1, 12), (7, 22), (14, 29), (12, 19), (6, 33), (10, 24), (3, 33), (0, 18), (11, 13), (11, 27), (15, 32), (21, 25), (1, 33), (7, 27), (4, 14), (5, 22), (18, 32), (10, 17), (17, 20), (3, 8), (16, 17), (16, 28), (6, 29), (17, 26), (0, 9), (11, 15), (19, 23), (19, 29), (1, 17), (13, 32), (7, 15), (0, 8), (16, 27), (2, 9), (11, 28), (30, 33)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_26407_aux.main_aux

