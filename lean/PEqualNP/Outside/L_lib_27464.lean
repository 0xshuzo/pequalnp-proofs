import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27464_aux

theorem perm3 (x y : Fin 3) (h : x ≠ y) :
    ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ σ x = 0 ∧ σ y = 1 := by
  revert x y
  decide

def L : List (ℕ × ℕ) := [(0, 11), (0, 13), (0, 21), (0, 30), (0, 33), (1, 10), (1, 14), (1, 37), (2, 20), (2, 25), (2, 35), (3, 5), (3, 20), (3, 30), (4, 9), (4, 18), (4, 19), (4, 29), (4, 36), (5, 22), (5, 25), (5, 35), (6, 11), (6, 20), (6, 30), (7, 20), (7, 25), (7, 27), (8, 14), (8, 36), (8, 37), (9, 11), (9, 15), (10, 16), (10, 24), (10, 34), (11, 15), (11, 17), (12, 14), (12, 17), (12, 20), (13, 14), (13, 24), (13, 32), (14, 18), (14, 19), (14, 26), (14, 28), (14, 34), (15, 20), (15, 27), (16, 23), (16, 26), (16, 31), (17, 21), (17, 27), (18, 32), (19, 23), (20, 21), (20, 22), (20, 33), (22, 31), (23, 29), (23, 34), (24, 31), (24, 37), (25, 31), (26, 29), (27, 31), (28, 29), (28, 36), (30, 32), (30, 35), (32, 36), (32, 37), (33, 35)]

set_option maxHeartbeats 0 in
theorem main_aux : ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ L, col e.1 ≠ col e.2 := by
  rintro ⟨col, h⟩
  obtain ⟨σ, hσ, h0, h1⟩ := perm3 (col 14) (col 13) (Ne.symm (h (13, 14) (by decide)))
  have ha : (σ ∘ col) 14 = 0 := h0
  have hb : (σ ∘ col) 13 = 1 := h1
  have e0 : (σ ∘ col) 0 ≠ (σ ∘ col) 11 := fun hne => h (0, 11) (by decide) (hσ hne)
  have e1 : (σ ∘ col) 0 ≠ (σ ∘ col) 13 := fun hne => h (0, 13) (by decide) (hσ hne)
  have e2 : (σ ∘ col) 0 ≠ (σ ∘ col) 21 := fun hne => h (0, 21) (by decide) (hσ hne)
  have e3 : (σ ∘ col) 0 ≠ (σ ∘ col) 30 := fun hne => h (0, 30) (by decide) (hσ hne)
  have e4 : (σ ∘ col) 0 ≠ (σ ∘ col) 33 := fun hne => h (0, 33) (by decide) (hσ hne)
  have e5 : (σ ∘ col) 1 ≠ (σ ∘ col) 10 := fun hne => h (1, 10) (by decide) (hσ hne)
  have e6 : (σ ∘ col) 1 ≠ (σ ∘ col) 14 := fun hne => h (1, 14) (by decide) (hσ hne)
  have e7 : (σ ∘ col) 1 ≠ (σ ∘ col) 37 := fun hne => h (1, 37) (by decide) (hσ hne)
  have e8 : (σ ∘ col) 2 ≠ (σ ∘ col) 20 := fun hne => h (2, 20) (by decide) (hσ hne)
  have e9 : (σ ∘ col) 2 ≠ (σ ∘ col) 25 := fun hne => h (2, 25) (by decide) (hσ hne)
  have e10 : (σ ∘ col) 2 ≠ (σ ∘ col) 35 := fun hne => h (2, 35) (by decide) (hσ hne)
  have e11 : (σ ∘ col) 3 ≠ (σ ∘ col) 5 := fun hne => h (3, 5) (by decide) (hσ hne)
  have e12 : (σ ∘ col) 3 ≠ (σ ∘ col) 20 := fun hne => h (3, 20) (by decide) (hσ hne)
  have e13 : (σ ∘ col) 3 ≠ (σ ∘ col) 30 := fun hne => h (3, 30) (by decide) (hσ hne)
  have e14 : (σ ∘ col) 4 ≠ (σ ∘ col) 9 := fun hne => h (4, 9) (by decide) (hσ hne)
  have e15 : (σ ∘ col) 4 ≠ (σ ∘ col) 18 := fun hne => h (4, 18) (by decide) (hσ hne)
  have e16 : (σ ∘ col) 4 ≠ (σ ∘ col) 19 := fun hne => h (4, 19) (by decide) (hσ hne)
  have e17 : (σ ∘ col) 4 ≠ (σ ∘ col) 29 := fun hne => h (4, 29) (by decide) (hσ hne)
  have e18 : (σ ∘ col) 4 ≠ (σ ∘ col) 36 := fun hne => h (4, 36) (by decide) (hσ hne)
  have e19 : (σ ∘ col) 5 ≠ (σ ∘ col) 22 := fun hne => h (5, 22) (by decide) (hσ hne)
  have e20 : (σ ∘ col) 5 ≠ (σ ∘ col) 25 := fun hne => h (5, 25) (by decide) (hσ hne)
  have e21 : (σ ∘ col) 5 ≠ (σ ∘ col) 35 := fun hne => h (5, 35) (by decide) (hσ hne)
  have e22 : (σ ∘ col) 6 ≠ (σ ∘ col) 11 := fun hne => h (6, 11) (by decide) (hσ hne)
  have e23 : (σ ∘ col) 6 ≠ (σ ∘ col) 20 := fun hne => h (6, 20) (by decide) (hσ hne)
  have e24 : (σ ∘ col) 6 ≠ (σ ∘ col) 30 := fun hne => h (6, 30) (by decide) (hσ hne)
  have e25 : (σ ∘ col) 7 ≠ (σ ∘ col) 20 := fun hne => h (7, 20) (by decide) (hσ hne)
  have e26 : (σ ∘ col) 7 ≠ (σ ∘ col) 25 := fun hne => h (7, 25) (by decide) (hσ hne)
  have e27 : (σ ∘ col) 7 ≠ (σ ∘ col) 27 := fun hne => h (7, 27) (by decide) (hσ hne)
  have e28 : (σ ∘ col) 8 ≠ (σ ∘ col) 14 := fun hne => h (8, 14) (by decide) (hσ hne)
  have e29 : (σ ∘ col) 8 ≠ (σ ∘ col) 36 := fun hne => h (8, 36) (by decide) (hσ hne)
  have e30 : (σ ∘ col) 8 ≠ (σ ∘ col) 37 := fun hne => h (8, 37) (by decide) (hσ hne)
  have e31 : (σ ∘ col) 9 ≠ (σ ∘ col) 11 := fun hne => h (9, 11) (by decide) (hσ hne)
  have e32 : (σ ∘ col) 9 ≠ (σ ∘ col) 15 := fun hne => h (9, 15) (by decide) (hσ hne)
  have e33 : (σ ∘ col) 10 ≠ (σ ∘ col) 16 := fun hne => h (10, 16) (by decide) (hσ hne)
  have e34 : (σ ∘ col) 10 ≠ (σ ∘ col) 24 := fun hne => h (10, 24) (by decide) (hσ hne)
  have e35 : (σ ∘ col) 10 ≠ (σ ∘ col) 34 := fun hne => h (10, 34) (by decide) (hσ hne)
  have e36 : (σ ∘ col) 11 ≠ (σ ∘ col) 15 := fun hne => h (11, 15) (by decide) (hσ hne)
  have e37 : (σ ∘ col) 11 ≠ (σ ∘ col) 17 := fun hne => h (11, 17) (by decide) (hσ hne)
  have e38 : (σ ∘ col) 12 ≠ (σ ∘ col) 14 := fun hne => h (12, 14) (by decide) (hσ hne)
  have e39 : (σ ∘ col) 12 ≠ (σ ∘ col) 17 := fun hne => h (12, 17) (by decide) (hσ hne)
  have e40 : (σ ∘ col) 12 ≠ (σ ∘ col) 20 := fun hne => h (12, 20) (by decide) (hσ hne)
  have e41 : (σ ∘ col) 13 ≠ (σ ∘ col) 14 := fun hne => h (13, 14) (by decide) (hσ hne)
  have e42 : (σ ∘ col) 13 ≠ (σ ∘ col) 24 := fun hne => h (13, 24) (by decide) (hσ hne)
  have e43 : (σ ∘ col) 13 ≠ (σ ∘ col) 32 := fun hne => h (13, 32) (by decide) (hσ hne)
  have e44 : (σ ∘ col) 14 ≠ (σ ∘ col) 18 := fun hne => h (14, 18) (by decide) (hσ hne)
  have e45 : (σ ∘ col) 14 ≠ (σ ∘ col) 19 := fun hne => h (14, 19) (by decide) (hσ hne)
  have e46 : (σ ∘ col) 14 ≠ (σ ∘ col) 26 := fun hne => h (14, 26) (by decide) (hσ hne)
  have e47 : (σ ∘ col) 14 ≠ (σ ∘ col) 28 := fun hne => h (14, 28) (by decide) (hσ hne)
  have e48 : (σ ∘ col) 14 ≠ (σ ∘ col) 34 := fun hne => h (14, 34) (by decide) (hσ hne)
  have e49 : (σ ∘ col) 15 ≠ (σ ∘ col) 20 := fun hne => h (15, 20) (by decide) (hσ hne)
  have e50 : (σ ∘ col) 15 ≠ (σ ∘ col) 27 := fun hne => h (15, 27) (by decide) (hσ hne)
  have e51 : (σ ∘ col) 16 ≠ (σ ∘ col) 23 := fun hne => h (16, 23) (by decide) (hσ hne)
  have e52 : (σ ∘ col) 16 ≠ (σ ∘ col) 26 := fun hne => h (16, 26) (by decide) (hσ hne)
  have e53 : (σ ∘ col) 16 ≠ (σ ∘ col) 31 := fun hne => h (16, 31) (by decide) (hσ hne)
  have e54 : (σ ∘ col) 17 ≠ (σ ∘ col) 21 := fun hne => h (17, 21) (by decide) (hσ hne)
  have e55 : (σ ∘ col) 17 ≠ (σ ∘ col) 27 := fun hne => h (17, 27) (by decide) (hσ hne)
  have e56 : (σ ∘ col) 18 ≠ (σ ∘ col) 32 := fun hne => h (18, 32) (by decide) (hσ hne)
  have e57 : (σ ∘ col) 19 ≠ (σ ∘ col) 23 := fun hne => h (19, 23) (by decide) (hσ hne)
  have e58 : (σ ∘ col) 20 ≠ (σ ∘ col) 21 := fun hne => h (20, 21) (by decide) (hσ hne)
  have e59 : (σ ∘ col) 20 ≠ (σ ∘ col) 22 := fun hne => h (20, 22) (by decide) (hσ hne)
  have e60 : (σ ∘ col) 20 ≠ (σ ∘ col) 33 := fun hne => h (20, 33) (by decide) (hσ hne)
  have e61 : (σ ∘ col) 22 ≠ (σ ∘ col) 31 := fun hne => h (22, 31) (by decide) (hσ hne)
  have e62 : (σ ∘ col) 23 ≠ (σ ∘ col) 29 := fun hne => h (23, 29) (by decide) (hσ hne)
  have e63 : (σ ∘ col) 23 ≠ (σ ∘ col) 34 := fun hne => h (23, 34) (by decide) (hσ hne)
  have e64 : (σ ∘ col) 24 ≠ (σ ∘ col) 31 := fun hne => h (24, 31) (by decide) (hσ hne)
  have e65 : (σ ∘ col) 24 ≠ (σ ∘ col) 37 := fun hne => h (24, 37) (by decide) (hσ hne)
  have e66 : (σ ∘ col) 25 ≠ (σ ∘ col) 31 := fun hne => h (25, 31) (by decide) (hσ hne)
  have e67 : (σ ∘ col) 26 ≠ (σ ∘ col) 29 := fun hne => h (26, 29) (by decide) (hσ hne)
  have e68 : (σ ∘ col) 27 ≠ (σ ∘ col) 31 := fun hne => h (27, 31) (by decide) (hσ hne)
  have e69 : (σ ∘ col) 28 ≠ (σ ∘ col) 29 := fun hne => h (28, 29) (by decide) (hσ hne)
  have e70 : (σ ∘ col) 28 ≠ (σ ∘ col) 36 := fun hne => h (28, 36) (by decide) (hσ hne)
  have e71 : (σ ∘ col) 30 ≠ (σ ∘ col) 32 := fun hne => h (30, 32) (by decide) (hσ hne)
  have e72 : (σ ∘ col) 30 ≠ (σ ∘ col) 35 := fun hne => h (30, 35) (by decide) (hσ hne)
  have e73 : (σ ∘ col) 32 ≠ (σ ∘ col) 36 := fun hne => h (32, 36) (by decide) (hσ hne)
  have e74 : (σ ∘ col) 32 ≠ (σ ∘ col) 37 := fun hne => h (32, 37) (by decide) (hσ hne)
  have e75 : (σ ∘ col) 33 ≠ (σ ∘ col) 35 := fun hne => h (33, 35) (by decide) (hσ hne)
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
  generalize d 34 = c34 at *
  generalize d 35 = c35 at *
  generalize d 36 = c36 at *
  generalize d 37 = c37 at *
  subst ha hb
  try simp at *
  fin_cases c0
  try simp at *
  fin_cases c11
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c7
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
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c3
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c7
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
  fin_cases c24
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c32
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c1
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
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c26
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c10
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c10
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c32
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c1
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
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c5
  try simp at *
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c20
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c1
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
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c36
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
  fin_cases c23
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c31
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c36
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
  fin_cases c23
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c2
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
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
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
  fin_cases c22
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c26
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
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c5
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
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c36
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
  fin_cases c32
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c7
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
  fin_cases c24
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c29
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
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c26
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
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c26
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c29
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
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c26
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
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c26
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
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
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c10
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
  try simp at *
  try simp at *
  fin_cases c24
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
  try simp at *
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
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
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
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c10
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c1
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
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c7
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
  fin_cases c24
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c3
  try simp at *
  fin_cases c31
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c7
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
  fin_cases c24
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c36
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
  fin_cases c22
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c31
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c36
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
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c22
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
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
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
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c4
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
  try simp at *
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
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
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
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
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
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
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c25
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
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
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c4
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
  try simp at *
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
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
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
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
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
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
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c7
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
  fin_cases c24
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c7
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
  fin_cases c24
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c3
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
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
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
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c10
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
  fin_cases c24
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c7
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
  fin_cases c25
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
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
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c10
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c26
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
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c26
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
  fin_cases c24
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c26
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
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c26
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
  try simp at *
  try simp at *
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
  fin_cases c20
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c1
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
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c26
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
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c2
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
  fin_cases c27
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c31
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c26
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
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c26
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c30
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c37
  try simp at *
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
  fin_cases c25
  try simp at *
  fin_cases c5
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
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c16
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
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c2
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
  fin_cases c24
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c20
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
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
  fin_cases c16
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  fin_cases c6
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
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
  fin_cases c22
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c37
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
  fin_cases c23
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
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
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c37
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
  fin_cases c23
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  fin_cases c6
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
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
  fin_cases c32
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c4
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
  try simp at *
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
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
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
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
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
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
  fin_cases c32
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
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
  fin_cases c32
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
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
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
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
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c31
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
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
  fin_cases c32
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c4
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
  try simp at *
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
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
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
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
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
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
  fin_cases c32
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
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
  fin_cases c32
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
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
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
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
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c2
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
  fin_cases c30
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c37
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
  fin_cases c23
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c37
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
  fin_cases c23
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  fin_cases c17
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
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c10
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c10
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c32
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c1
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
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c31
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
  fin_cases c5
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c20
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c1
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
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c36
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
  fin_cases c23
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c31
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c1
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c36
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
  fin_cases c23
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  fin_cases c17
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

end PEqualNP.Outside.L_lib_27464_aux

theorem PEqualNP.Outside.L_lib_27464 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 11), (0, 13), (0, 21), (0, 30), (0, 33), (1, 10), (1, 14), (1, 37), (2, 20), (2, 25), (2, 35), (3, 5), (3, 20), (3, 30), (4, 9), (4, 18), (4, 19), (4, 29), (4, 36), (5, 22), (5, 25), (5, 35), (6, 11), (6, 20), (6, 30), (7, 20), (7, 25), (7, 27), (8, 14), (8, 36), (8, 37), (9, 11), (9, 15), (10, 16), (10, 24), (10, 34), (11, 15), (11, 17), (12, 14), (12, 17), (12, 20), (13, 14), (13, 24), (13, 32), (14, 18), (14, 19), (14, 26), (14, 28), (14, 34), (15, 20), (15, 27), (16, 23), (16, 26), (16, 31), (17, 21), (17, 27), (18, 32), (19, 23), (20, 21), (20, 22), (20, 33), (22, 31), (23, 29), (23, 34), (24, 31), (24, 37), (25, 31), (26, 29), (27, 31), (28, 29), (28, 36), (30, 32), (30, 35), (32, 36), (32, 37), (33, 35)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27464_aux.main_aux

