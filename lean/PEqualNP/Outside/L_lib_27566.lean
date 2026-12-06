import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27566_aux

theorem perm3 (x y : Fin 3) (h : x ≠ y) :
    ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ σ x = 0 ∧ σ y = 1 := by
  revert x y
  decide

def g1_L : List (ℕ × ℕ) := [(0, 11), (0, 28), (0, 37), (1, 2), (1, 13), (1, 24), (2, 6), (2, 9), (2, 19), (2, 23), (3, 27), (3, 36), (3, 40), (3, 45), (4, 7), (4, 12), (4, 36), (4, 40), (5, 8), (5, 10), (5, 43), (5, 46), (6, 13), (6, 14), (7, 16), (7, 18), (7, 20), (8, 14), (8, 25), (8, 36), (9, 30), (9, 36), (10, 29), (10, 32), (10, 34), (11, 17), (11, 31), (11, 41), (12, 16), (12, 28), (13, 22), (13, 46), (14, 19), (14, 46), (15, 29), (15, 33), (15, 34), (15, 43), (16, 17), (16, 31), (17, 18), (17, 45), (18, 21), (18, 39), (19, 20), (20, 21), (20, 37), (21, 38), (21, 42), (22, 24), (22, 33), (22, 34), (23, 24), (23, 30), (24, 26), (25, 29), (25, 43), (25, 44), (26, 30), (26, 33), (26, 35), (27, 28), (27, 39), (28, 31), (28, 38), (28, 40), (28, 42), (29, 35), (30, 44), (32, 33), (32, 35), (32, 43), (34, 46), (35, 44), (36, 41), (36, 44), (37, 41), (37, 42), (38, 39), (39, 45), (41, 45)]

def g2_L : List (ℕ × ℕ) := [(36, 19), (1, 2), (1, 13), (1, 24), (2, 6), (2, 9), (2, 19), (2, 23), (5, 8), (5, 10), (5, 43), (5, 46), (6, 13), (6, 14), (8, 14), (8, 25), (8, 36), (9, 30), (9, 36), (10, 29), (10, 32), (10, 34), (13, 22), (13, 46), (14, 19), (14, 46), (15, 29), (15, 33), (15, 34), (15, 43), (22, 24), (22, 33), (22, 34), (23, 24), (23, 30), (24, 26), (25, 29), (25, 43), (25, 44), (26, 30), (26, 33), (26, 35), (29, 35), (30, 44), (32, 33), (32, 35), (32, 43), (34, 46), (35, 44), (36, 44)]

set_option maxHeartbeats 0 in
theorem g2 : ∀ col : ℕ → Fin 3, (∀ e ∈ g2_L, col e.1 ≠ col e.2) → False := by
  intro col h
  obtain ⟨σ, hσ, h0, h1⟩ := perm3 (col 2) (col 1) (Ne.symm (h (1, 2) (by decide)))
  have ha : (σ ∘ col) 2 = 0 := h0
  have hb : (σ ∘ col) 1 = 1 := h1
  have e0 : (σ ∘ col) 36 ≠ (σ ∘ col) 19 := fun hne => h (36, 19) (by decide) (hσ hne)
  have e1 : (σ ∘ col) 1 ≠ (σ ∘ col) 2 := fun hne => h (1, 2) (by decide) (hσ hne)
  have e2 : (σ ∘ col) 1 ≠ (σ ∘ col) 13 := fun hne => h (1, 13) (by decide) (hσ hne)
  have e3 : (σ ∘ col) 1 ≠ (σ ∘ col) 24 := fun hne => h (1, 24) (by decide) (hσ hne)
  have e4 : (σ ∘ col) 2 ≠ (σ ∘ col) 6 := fun hne => h (2, 6) (by decide) (hσ hne)
  have e5 : (σ ∘ col) 2 ≠ (σ ∘ col) 9 := fun hne => h (2, 9) (by decide) (hσ hne)
  have e6 : (σ ∘ col) 2 ≠ (σ ∘ col) 19 := fun hne => h (2, 19) (by decide) (hσ hne)
  have e7 : (σ ∘ col) 2 ≠ (σ ∘ col) 23 := fun hne => h (2, 23) (by decide) (hσ hne)
  have e8 : (σ ∘ col) 5 ≠ (σ ∘ col) 8 := fun hne => h (5, 8) (by decide) (hσ hne)
  have e9 : (σ ∘ col) 5 ≠ (σ ∘ col) 10 := fun hne => h (5, 10) (by decide) (hσ hne)
  have e10 : (σ ∘ col) 5 ≠ (σ ∘ col) 43 := fun hne => h (5, 43) (by decide) (hσ hne)
  have e11 : (σ ∘ col) 5 ≠ (σ ∘ col) 46 := fun hne => h (5, 46) (by decide) (hσ hne)
  have e12 : (σ ∘ col) 6 ≠ (σ ∘ col) 13 := fun hne => h (6, 13) (by decide) (hσ hne)
  have e13 : (σ ∘ col) 6 ≠ (σ ∘ col) 14 := fun hne => h (6, 14) (by decide) (hσ hne)
  have e14 : (σ ∘ col) 8 ≠ (σ ∘ col) 14 := fun hne => h (8, 14) (by decide) (hσ hne)
  have e15 : (σ ∘ col) 8 ≠ (σ ∘ col) 25 := fun hne => h (8, 25) (by decide) (hσ hne)
  have e16 : (σ ∘ col) 8 ≠ (σ ∘ col) 36 := fun hne => h (8, 36) (by decide) (hσ hne)
  have e17 : (σ ∘ col) 9 ≠ (σ ∘ col) 30 := fun hne => h (9, 30) (by decide) (hσ hne)
  have e18 : (σ ∘ col) 9 ≠ (σ ∘ col) 36 := fun hne => h (9, 36) (by decide) (hσ hne)
  have e19 : (σ ∘ col) 10 ≠ (σ ∘ col) 29 := fun hne => h (10, 29) (by decide) (hσ hne)
  have e20 : (σ ∘ col) 10 ≠ (σ ∘ col) 32 := fun hne => h (10, 32) (by decide) (hσ hne)
  have e21 : (σ ∘ col) 10 ≠ (σ ∘ col) 34 := fun hne => h (10, 34) (by decide) (hσ hne)
  have e22 : (σ ∘ col) 13 ≠ (σ ∘ col) 22 := fun hne => h (13, 22) (by decide) (hσ hne)
  have e23 : (σ ∘ col) 13 ≠ (σ ∘ col) 46 := fun hne => h (13, 46) (by decide) (hσ hne)
  have e24 : (σ ∘ col) 14 ≠ (σ ∘ col) 19 := fun hne => h (14, 19) (by decide) (hσ hne)
  have e25 : (σ ∘ col) 14 ≠ (σ ∘ col) 46 := fun hne => h (14, 46) (by decide) (hσ hne)
  have e26 : (σ ∘ col) 15 ≠ (σ ∘ col) 29 := fun hne => h (15, 29) (by decide) (hσ hne)
  have e27 : (σ ∘ col) 15 ≠ (σ ∘ col) 33 := fun hne => h (15, 33) (by decide) (hσ hne)
  have e28 : (σ ∘ col) 15 ≠ (σ ∘ col) 34 := fun hne => h (15, 34) (by decide) (hσ hne)
  have e29 : (σ ∘ col) 15 ≠ (σ ∘ col) 43 := fun hne => h (15, 43) (by decide) (hσ hne)
  have e30 : (σ ∘ col) 22 ≠ (σ ∘ col) 24 := fun hne => h (22, 24) (by decide) (hσ hne)
  have e31 : (σ ∘ col) 22 ≠ (σ ∘ col) 33 := fun hne => h (22, 33) (by decide) (hσ hne)
  have e32 : (σ ∘ col) 22 ≠ (σ ∘ col) 34 := fun hne => h (22, 34) (by decide) (hσ hne)
  have e33 : (σ ∘ col) 23 ≠ (σ ∘ col) 24 := fun hne => h (23, 24) (by decide) (hσ hne)
  have e34 : (σ ∘ col) 23 ≠ (σ ∘ col) 30 := fun hne => h (23, 30) (by decide) (hσ hne)
  have e35 : (σ ∘ col) 24 ≠ (σ ∘ col) 26 := fun hne => h (24, 26) (by decide) (hσ hne)
  have e36 : (σ ∘ col) 25 ≠ (σ ∘ col) 29 := fun hne => h (25, 29) (by decide) (hσ hne)
  have e37 : (σ ∘ col) 25 ≠ (σ ∘ col) 43 := fun hne => h (25, 43) (by decide) (hσ hne)
  have e38 : (σ ∘ col) 25 ≠ (σ ∘ col) 44 := fun hne => h (25, 44) (by decide) (hσ hne)
  have e39 : (σ ∘ col) 26 ≠ (σ ∘ col) 30 := fun hne => h (26, 30) (by decide) (hσ hne)
  have e40 : (σ ∘ col) 26 ≠ (σ ∘ col) 33 := fun hne => h (26, 33) (by decide) (hσ hne)
  have e41 : (σ ∘ col) 26 ≠ (σ ∘ col) 35 := fun hne => h (26, 35) (by decide) (hσ hne)
  have e42 : (σ ∘ col) 29 ≠ (σ ∘ col) 35 := fun hne => h (29, 35) (by decide) (hσ hne)
  have e43 : (σ ∘ col) 30 ≠ (σ ∘ col) 44 := fun hne => h (30, 44) (by decide) (hσ hne)
  have e44 : (σ ∘ col) 32 ≠ (σ ∘ col) 33 := fun hne => h (32, 33) (by decide) (hσ hne)
  have e45 : (σ ∘ col) 32 ≠ (σ ∘ col) 35 := fun hne => h (32, 35) (by decide) (hσ hne)
  have e46 : (σ ∘ col) 32 ≠ (σ ∘ col) 43 := fun hne => h (32, 43) (by decide) (hσ hne)
  have e47 : (σ ∘ col) 34 ≠ (σ ∘ col) 46 := fun hne => h (34, 46) (by decide) (hσ hne)
  have e48 : (σ ∘ col) 35 ≠ (σ ∘ col) 44 := fun hne => h (35, 44) (by decide) (hσ hne)
  have e49 : (σ ∘ col) 36 ≠ (σ ∘ col) 44 := fun hne => h (36, 44) (by decide) (hσ hne)
  clear h h0 h1
  generalize σ ∘ col = d at *
  generalize d 1 = c1 at *
  generalize d 2 = c2 at *
  generalize d 5 = c5 at *
  generalize d 6 = c6 at *
  generalize d 8 = c8 at *
  generalize d 9 = c9 at *
  generalize d 10 = c10 at *
  generalize d 13 = c13 at *
  generalize d 14 = c14 at *
  generalize d 15 = c15 at *
  generalize d 19 = c19 at *
  generalize d 22 = c22 at *
  generalize d 23 = c23 at *
  generalize d 24 = c24 at *
  generalize d 25 = c25 at *
  generalize d 26 = c26 at *
  generalize d 29 = c29 at *
  generalize d 30 = c30 at *
  generalize d 32 = c32 at *
  generalize d 33 = c33 at *
  generalize d 34 = c34 at *
  generalize d 35 = c35 at *
  generalize d 36 = c36 at *
  generalize d 43 = c43 at *
  generalize d 44 = c44 at *
  generalize d 46 = c46 at *
  subst ha hb
  try simp at *
  fin_cases c13
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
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
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c10
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  fin_cases c36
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
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  fin_cases c14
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
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c9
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
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c9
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
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  try simp at *
  fin_cases c43
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c29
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
  fin_cases c35
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c25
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
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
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
  fin_cases c26
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c36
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
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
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
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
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
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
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
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  fin_cases c36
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c43
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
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
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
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
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  try simp at *
  fin_cases c43
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c34
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c33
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
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c44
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
  fin_cases c6
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c33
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
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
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
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c43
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
  fin_cases c6
  try simp at *
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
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
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  fin_cases c29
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
  fin_cases c29
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c44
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
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  fin_cases c25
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
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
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
  fin_cases c14
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c35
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
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c35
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
  fin_cases c46
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c29
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c35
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
  fin_cases c46
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  fin_cases c25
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
  fin_cases c15
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c35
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
  fin_cases c8
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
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
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c29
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
  fin_cases c43
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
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
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c43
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
  fin_cases c6
  try simp at *
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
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
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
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
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c35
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
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c35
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
  fin_cases c46
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c29
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c35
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
  fin_cases c46
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c36
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c35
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
  fin_cases c8
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c29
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
  fin_cases c43
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c6
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c24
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
  fin_cases c15
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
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
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  fin_cases c26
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
  fin_cases c30
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c9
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
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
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
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c8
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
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
  fin_cases c33
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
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
  fin_cases c10
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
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
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c43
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
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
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
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c43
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
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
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
  fin_cases c29
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c8
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c43
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c35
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
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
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
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c22
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c22
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c35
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
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  fin_cases c33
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
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c32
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
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c43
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
  fin_cases c43
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c26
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
  fin_cases c29
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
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
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c46
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c22
  try simp at *
  fin_cases c24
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
  fin_cases c15
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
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
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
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
  fin_cases c25
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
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
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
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
  fin_cases c29
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c9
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
  fin_cases c34
  try simp at *
  fin_cases c22
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c22
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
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
  fin_cases c15
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  fin_cases c33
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
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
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
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c43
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
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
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
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c43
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
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c32
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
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
  fin_cases c29
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c43
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c33
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c9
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
  fin_cases c33
  try simp at *
  fin_cases c32
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c26
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c9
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

def g3_L : List (ℕ × ℕ) := [(36, 20), (0, 11), (0, 28), (0, 37), (3, 27), (3, 36), (3, 40), (3, 45), (4, 7), (4, 12), (4, 36), (4, 40), (7, 16), (7, 18), (7, 20), (11, 17), (11, 31), (11, 41), (12, 16), (12, 28), (16, 17), (16, 31), (17, 18), (17, 45), (18, 21), (18, 39), (20, 21), (20, 37), (21, 38), (21, 42), (27, 28), (27, 39), (28, 31), (28, 38), (28, 40), (28, 42), (36, 41), (37, 41), (37, 42), (38, 39), (39, 45), (41, 45)]

set_option maxHeartbeats 0 in
theorem g3 : ∀ col : ℕ → Fin 3, (∀ e ∈ g3_L, col e.1 ≠ col e.2) → False := by
  intro col h
  obtain ⟨σ, hσ, h0, h1⟩ := perm3 (col 28) (col 0) (Ne.symm (h (0, 28) (by decide)))
  have ha : (σ ∘ col) 28 = 0 := h0
  have hb : (σ ∘ col) 0 = 1 := h1
  have e0 : (σ ∘ col) 36 ≠ (σ ∘ col) 20 := fun hne => h (36, 20) (by decide) (hσ hne)
  have e1 : (σ ∘ col) 0 ≠ (σ ∘ col) 11 := fun hne => h (0, 11) (by decide) (hσ hne)
  have e2 : (σ ∘ col) 0 ≠ (σ ∘ col) 28 := fun hne => h (0, 28) (by decide) (hσ hne)
  have e3 : (σ ∘ col) 0 ≠ (σ ∘ col) 37 := fun hne => h (0, 37) (by decide) (hσ hne)
  have e4 : (σ ∘ col) 3 ≠ (σ ∘ col) 27 := fun hne => h (3, 27) (by decide) (hσ hne)
  have e5 : (σ ∘ col) 3 ≠ (σ ∘ col) 36 := fun hne => h (3, 36) (by decide) (hσ hne)
  have e6 : (σ ∘ col) 3 ≠ (σ ∘ col) 40 := fun hne => h (3, 40) (by decide) (hσ hne)
  have e7 : (σ ∘ col) 3 ≠ (σ ∘ col) 45 := fun hne => h (3, 45) (by decide) (hσ hne)
  have e8 : (σ ∘ col) 4 ≠ (σ ∘ col) 7 := fun hne => h (4, 7) (by decide) (hσ hne)
  have e9 : (σ ∘ col) 4 ≠ (σ ∘ col) 12 := fun hne => h (4, 12) (by decide) (hσ hne)
  have e10 : (σ ∘ col) 4 ≠ (σ ∘ col) 36 := fun hne => h (4, 36) (by decide) (hσ hne)
  have e11 : (σ ∘ col) 4 ≠ (σ ∘ col) 40 := fun hne => h (4, 40) (by decide) (hσ hne)
  have e12 : (σ ∘ col) 7 ≠ (σ ∘ col) 16 := fun hne => h (7, 16) (by decide) (hσ hne)
  have e13 : (σ ∘ col) 7 ≠ (σ ∘ col) 18 := fun hne => h (7, 18) (by decide) (hσ hne)
  have e14 : (σ ∘ col) 7 ≠ (σ ∘ col) 20 := fun hne => h (7, 20) (by decide) (hσ hne)
  have e15 : (σ ∘ col) 11 ≠ (σ ∘ col) 17 := fun hne => h (11, 17) (by decide) (hσ hne)
  have e16 : (σ ∘ col) 11 ≠ (σ ∘ col) 31 := fun hne => h (11, 31) (by decide) (hσ hne)
  have e17 : (σ ∘ col) 11 ≠ (σ ∘ col) 41 := fun hne => h (11, 41) (by decide) (hσ hne)
  have e18 : (σ ∘ col) 12 ≠ (σ ∘ col) 16 := fun hne => h (12, 16) (by decide) (hσ hne)
  have e19 : (σ ∘ col) 12 ≠ (σ ∘ col) 28 := fun hne => h (12, 28) (by decide) (hσ hne)
  have e20 : (σ ∘ col) 16 ≠ (σ ∘ col) 17 := fun hne => h (16, 17) (by decide) (hσ hne)
  have e21 : (σ ∘ col) 16 ≠ (σ ∘ col) 31 := fun hne => h (16, 31) (by decide) (hσ hne)
  have e22 : (σ ∘ col) 17 ≠ (σ ∘ col) 18 := fun hne => h (17, 18) (by decide) (hσ hne)
  have e23 : (σ ∘ col) 17 ≠ (σ ∘ col) 45 := fun hne => h (17, 45) (by decide) (hσ hne)
  have e24 : (σ ∘ col) 18 ≠ (σ ∘ col) 21 := fun hne => h (18, 21) (by decide) (hσ hne)
  have e25 : (σ ∘ col) 18 ≠ (σ ∘ col) 39 := fun hne => h (18, 39) (by decide) (hσ hne)
  have e26 : (σ ∘ col) 20 ≠ (σ ∘ col) 21 := fun hne => h (20, 21) (by decide) (hσ hne)
  have e27 : (σ ∘ col) 20 ≠ (σ ∘ col) 37 := fun hne => h (20, 37) (by decide) (hσ hne)
  have e28 : (σ ∘ col) 21 ≠ (σ ∘ col) 38 := fun hne => h (21, 38) (by decide) (hσ hne)
  have e29 : (σ ∘ col) 21 ≠ (σ ∘ col) 42 := fun hne => h (21, 42) (by decide) (hσ hne)
  have e30 : (σ ∘ col) 27 ≠ (σ ∘ col) 28 := fun hne => h (27, 28) (by decide) (hσ hne)
  have e31 : (σ ∘ col) 27 ≠ (σ ∘ col) 39 := fun hne => h (27, 39) (by decide) (hσ hne)
  have e32 : (σ ∘ col) 28 ≠ (σ ∘ col) 31 := fun hne => h (28, 31) (by decide) (hσ hne)
  have e33 : (σ ∘ col) 28 ≠ (σ ∘ col) 38 := fun hne => h (28, 38) (by decide) (hσ hne)
  have e34 : (σ ∘ col) 28 ≠ (σ ∘ col) 40 := fun hne => h (28, 40) (by decide) (hσ hne)
  have e35 : (σ ∘ col) 28 ≠ (σ ∘ col) 42 := fun hne => h (28, 42) (by decide) (hσ hne)
  have e36 : (σ ∘ col) 36 ≠ (σ ∘ col) 41 := fun hne => h (36, 41) (by decide) (hσ hne)
  have e37 : (σ ∘ col) 37 ≠ (σ ∘ col) 41 := fun hne => h (37, 41) (by decide) (hσ hne)
  have e38 : (σ ∘ col) 37 ≠ (σ ∘ col) 42 := fun hne => h (37, 42) (by decide) (hσ hne)
  have e39 : (σ ∘ col) 38 ≠ (σ ∘ col) 39 := fun hne => h (38, 39) (by decide) (hσ hne)
  have e40 : (σ ∘ col) 39 ≠ (σ ∘ col) 45 := fun hne => h (39, 45) (by decide) (hσ hne)
  have e41 : (σ ∘ col) 41 ≠ (σ ∘ col) 45 := fun hne => h (41, 45) (by decide) (hσ hne)
  clear h h0 h1
  generalize σ ∘ col = d at *
  generalize d 0 = c0 at *
  generalize d 3 = c3 at *
  generalize d 4 = c4 at *
  generalize d 7 = c7 at *
  generalize d 11 = c11 at *
  generalize d 12 = c12 at *
  generalize d 16 = c16 at *
  generalize d 17 = c17 at *
  generalize d 18 = c18 at *
  generalize d 20 = c20 at *
  generalize d 21 = c21 at *
  generalize d 27 = c27 at *
  generalize d 28 = c28 at *
  generalize d 31 = c31 at *
  generalize d 36 = c36 at *
  generalize d 37 = c37 at *
  generalize d 38 = c38 at *
  generalize d 39 = c39 at *
  generalize d 40 = c40 at *
  generalize d 41 = c41 at *
  generalize d 42 = c42 at *
  generalize d 45 = c45 at *
  subst ha hb
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c45
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c37
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c40
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c4
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c45
  try simp at *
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
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c45
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c40
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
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
  fin_cases c39
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c45
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c37
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c40
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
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
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  fin_cases c3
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
  fin_cases c40
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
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
  fin_cases c39
  try simp at *
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c41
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
  fin_cases c4
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c41
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c40
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c41
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c40
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c37
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c40
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  fin_cases c36
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c4
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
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
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  fin_cases c3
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
  fin_cases c40
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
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
  fin_cases c39
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c4
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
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
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  fin_cases c41
  try simp at *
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
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c40
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c37
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  fin_cases c45
  try simp at *
  try simp at *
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
  fin_cases c36
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *

theorem g1 : ∀ col : ℕ → Fin 3, (∀ e ∈ g1_L, col e.1 ≠ col e.2) → False := by
  intro col h
  have s1 : ∀ e ∈ g2_L.tail, e ∈ g1_L := by decide
  have s2 : ∀ e ∈ g3_L.tail, e ∈ g1_L := by decide
  have a1 : col 36 = col 19 := by
    by_contra hne
    exact g2 col (fun e he => by
      rcases List.mem_cons.mp he with rfl | he2
      · exact hne
      · exact h e (s1 e he2))
  have a2 : col 36 = col 20 := by
    by_contra hne
    exact g3 col (fun e he => by
      rcases List.mem_cons.mp he with rfl | he2
      · exact hne
      · exact h e (s2 e he2))
  exact h (19, 20) (by decide) (a1.symm.trans a2)

end PEqualNP.Outside.L_lib_27566_aux

theorem PEqualNP.Outside.L_lib_27566 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 11), (0, 28), (0, 37), (1, 2), (1, 13), (1, 24), (2, 6), (2, 9), (2, 19), (2, 23), (3, 27), (3, 36), (3, 40), (3, 45), (4, 7), (4, 12), (4, 36), (4, 40), (5, 8), (5, 10), (5, 43), (5, 46), (6, 13), (6, 14), (7, 16), (7, 18), (7, 20), (8, 14), (8, 25), (8, 36), (9, 30), (9, 36), (10, 29), (10, 32), (10, 34), (11, 17), (11, 31), (11, 41), (12, 16), (12, 28), (13, 22), (13, 46), (14, 19), (14, 46), (15, 29), (15, 33), (15, 34), (15, 43), (16, 17), (16, 31), (17, 18), (17, 45), (18, 21), (18, 39), (19, 20), (20, 21), (20, 37), (21, 38), (21, 42), (22, 24), (22, 33), (22, 34), (23, 24), (23, 30), (24, 26), (25, 29), (25, 43), (25, 44), (26, 30), (26, 33), (26, 35), (27, 28), (27, 39), (28, 31), (28, 38), (28, 40), (28, 42), (29, 35), (30, 44), (32, 33), (32, 35), (32, 43), (34, 46), (35, 44), (36, 41), (36, 44), (37, 41), (37, 42), (38, 39), (39, 45), (41, 45)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact fun ⟨col, h⟩ => PEqualNP.Outside.L_lib_27566_aux.g1 col h
