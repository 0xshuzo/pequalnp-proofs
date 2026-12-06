import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27605_aux

theorem perm3 (x y : Fin 3) (h : x ≠ y) :
    ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ σ x = 0 ∧ σ y = 1 := by
  revert x y
  decide

def g1_L : List (ℕ × ℕ) := [(0, 11), (0, 32), (0, 43), (1, 22), (1, 26), (1, 44), (2, 4), (2, 22), (2, 42), (3, 22), (3, 24), (3, 34), (4, 7), (4, 8), (4, 45), (5, 19), (5, 21), (5, 33), (5, 41), (6, 20), (6, 25), (6, 28), (6, 49), (7, 11), (7, 16), (7, 42), (8, 16), (8, 26), (8, 38), (9, 25), (9, 28), (9, 44), (9, 47), (10, 24), (10, 34), (10, 35), (10, 37), (11, 13), (11, 40), (12, 26), (12, 38), (12, 44), (12, 47), (13, 17), (13, 32), (14, 21), (14, 27), (14, 33), (14, 50), (15, 22), (15, 34), (15, 42), (16, 22), (17, 29), (17, 31), (17, 43), (18, 19), (18, 21), (18, 46), (19, 27), (19, 50), (20, 22), (20, 24), (21, 40), (22, 25), (22, 29), (22, 35), (22, 36), (22, 37), (22, 38), (22, 45), (22, 47), (22, 48), (23, 29), (23, 34), (23, 37), (23, 42), (24, 49), (26, 45), (27, 46), (28, 36), (28, 48), (29, 30), (29, 39), (30, 32), (30, 43), (31, 32), (31, 40), (32, 39), (33, 46), (35, 49), (36, 49), (39, 40), (41, 46), (41, 50), (43, 46), (43, 50), (44, 48)]

def g2_L : List (ℕ × ℕ) := [(29, 7), (1, 22), (1, 26), (1, 44), (2, 4), (2, 22), (2, 42), (3, 22), (3, 24), (3, 34), (4, 7), (4, 8), (4, 45), (6, 20), (6, 25), (6, 28), (6, 49), (7, 16), (7, 42), (8, 16), (8, 26), (8, 38), (9, 25), (9, 28), (9, 44), (9, 47), (10, 24), (10, 34), (10, 35), (10, 37), (12, 26), (12, 38), (12, 44), (12, 47), (15, 22), (15, 34), (15, 42), (16, 22), (20, 22), (20, 24), (22, 25), (22, 29), (22, 35), (22, 36), (22, 37), (22, 38), (22, 45), (22, 47), (22, 48), (23, 29), (23, 34), (23, 37), (23, 42), (24, 49), (26, 45), (28, 36), (28, 48), (35, 49), (36, 49), (44, 48)]

set_option maxHeartbeats 0 in
theorem g2 : ∀ col : ℕ → Fin 3, (∀ e ∈ g2_L, col e.1 ≠ col e.2) → False := by
  intro col h
  obtain ⟨σ, hσ, h0, h1⟩ := perm3 (col 22) (col 1) (Ne.symm (h (1, 22) (by decide)))
  have ha : (σ ∘ col) 22 = 0 := h0
  have hb : (σ ∘ col) 1 = 1 := h1
  have e0 : (σ ∘ col) 29 ≠ (σ ∘ col) 7 := fun hne => h (29, 7) (by decide) (hσ hne)
  have e1 : (σ ∘ col) 1 ≠ (σ ∘ col) 22 := fun hne => h (1, 22) (by decide) (hσ hne)
  have e2 : (σ ∘ col) 1 ≠ (σ ∘ col) 26 := fun hne => h (1, 26) (by decide) (hσ hne)
  have e3 : (σ ∘ col) 1 ≠ (σ ∘ col) 44 := fun hne => h (1, 44) (by decide) (hσ hne)
  have e4 : (σ ∘ col) 2 ≠ (σ ∘ col) 4 := fun hne => h (2, 4) (by decide) (hσ hne)
  have e5 : (σ ∘ col) 2 ≠ (σ ∘ col) 22 := fun hne => h (2, 22) (by decide) (hσ hne)
  have e6 : (σ ∘ col) 2 ≠ (σ ∘ col) 42 := fun hne => h (2, 42) (by decide) (hσ hne)
  have e7 : (σ ∘ col) 3 ≠ (σ ∘ col) 22 := fun hne => h (3, 22) (by decide) (hσ hne)
  have e8 : (σ ∘ col) 3 ≠ (σ ∘ col) 24 := fun hne => h (3, 24) (by decide) (hσ hne)
  have e9 : (σ ∘ col) 3 ≠ (σ ∘ col) 34 := fun hne => h (3, 34) (by decide) (hσ hne)
  have e10 : (σ ∘ col) 4 ≠ (σ ∘ col) 7 := fun hne => h (4, 7) (by decide) (hσ hne)
  have e11 : (σ ∘ col) 4 ≠ (σ ∘ col) 8 := fun hne => h (4, 8) (by decide) (hσ hne)
  have e12 : (σ ∘ col) 4 ≠ (σ ∘ col) 45 := fun hne => h (4, 45) (by decide) (hσ hne)
  have e13 : (σ ∘ col) 6 ≠ (σ ∘ col) 20 := fun hne => h (6, 20) (by decide) (hσ hne)
  have e14 : (σ ∘ col) 6 ≠ (σ ∘ col) 25 := fun hne => h (6, 25) (by decide) (hσ hne)
  have e15 : (σ ∘ col) 6 ≠ (σ ∘ col) 28 := fun hne => h (6, 28) (by decide) (hσ hne)
  have e16 : (σ ∘ col) 6 ≠ (σ ∘ col) 49 := fun hne => h (6, 49) (by decide) (hσ hne)
  have e17 : (σ ∘ col) 7 ≠ (σ ∘ col) 16 := fun hne => h (7, 16) (by decide) (hσ hne)
  have e18 : (σ ∘ col) 7 ≠ (σ ∘ col) 42 := fun hne => h (7, 42) (by decide) (hσ hne)
  have e19 : (σ ∘ col) 8 ≠ (σ ∘ col) 16 := fun hne => h (8, 16) (by decide) (hσ hne)
  have e20 : (σ ∘ col) 8 ≠ (σ ∘ col) 26 := fun hne => h (8, 26) (by decide) (hσ hne)
  have e21 : (σ ∘ col) 8 ≠ (σ ∘ col) 38 := fun hne => h (8, 38) (by decide) (hσ hne)
  have e22 : (σ ∘ col) 9 ≠ (σ ∘ col) 25 := fun hne => h (9, 25) (by decide) (hσ hne)
  have e23 : (σ ∘ col) 9 ≠ (σ ∘ col) 28 := fun hne => h (9, 28) (by decide) (hσ hne)
  have e24 : (σ ∘ col) 9 ≠ (σ ∘ col) 44 := fun hne => h (9, 44) (by decide) (hσ hne)
  have e25 : (σ ∘ col) 9 ≠ (σ ∘ col) 47 := fun hne => h (9, 47) (by decide) (hσ hne)
  have e26 : (σ ∘ col) 10 ≠ (σ ∘ col) 24 := fun hne => h (10, 24) (by decide) (hσ hne)
  have e27 : (σ ∘ col) 10 ≠ (σ ∘ col) 34 := fun hne => h (10, 34) (by decide) (hσ hne)
  have e28 : (σ ∘ col) 10 ≠ (σ ∘ col) 35 := fun hne => h (10, 35) (by decide) (hσ hne)
  have e29 : (σ ∘ col) 10 ≠ (σ ∘ col) 37 := fun hne => h (10, 37) (by decide) (hσ hne)
  have e30 : (σ ∘ col) 12 ≠ (σ ∘ col) 26 := fun hne => h (12, 26) (by decide) (hσ hne)
  have e31 : (σ ∘ col) 12 ≠ (σ ∘ col) 38 := fun hne => h (12, 38) (by decide) (hσ hne)
  have e32 : (σ ∘ col) 12 ≠ (σ ∘ col) 44 := fun hne => h (12, 44) (by decide) (hσ hne)
  have e33 : (σ ∘ col) 12 ≠ (σ ∘ col) 47 := fun hne => h (12, 47) (by decide) (hσ hne)
  have e34 : (σ ∘ col) 15 ≠ (σ ∘ col) 22 := fun hne => h (15, 22) (by decide) (hσ hne)
  have e35 : (σ ∘ col) 15 ≠ (σ ∘ col) 34 := fun hne => h (15, 34) (by decide) (hσ hne)
  have e36 : (σ ∘ col) 15 ≠ (σ ∘ col) 42 := fun hne => h (15, 42) (by decide) (hσ hne)
  have e37 : (σ ∘ col) 16 ≠ (σ ∘ col) 22 := fun hne => h (16, 22) (by decide) (hσ hne)
  have e38 : (σ ∘ col) 20 ≠ (σ ∘ col) 22 := fun hne => h (20, 22) (by decide) (hσ hne)
  have e39 : (σ ∘ col) 20 ≠ (σ ∘ col) 24 := fun hne => h (20, 24) (by decide) (hσ hne)
  have e40 : (σ ∘ col) 22 ≠ (σ ∘ col) 25 := fun hne => h (22, 25) (by decide) (hσ hne)
  have e41 : (σ ∘ col) 22 ≠ (σ ∘ col) 29 := fun hne => h (22, 29) (by decide) (hσ hne)
  have e42 : (σ ∘ col) 22 ≠ (σ ∘ col) 35 := fun hne => h (22, 35) (by decide) (hσ hne)
  have e43 : (σ ∘ col) 22 ≠ (σ ∘ col) 36 := fun hne => h (22, 36) (by decide) (hσ hne)
  have e44 : (σ ∘ col) 22 ≠ (σ ∘ col) 37 := fun hne => h (22, 37) (by decide) (hσ hne)
  have e45 : (σ ∘ col) 22 ≠ (σ ∘ col) 38 := fun hne => h (22, 38) (by decide) (hσ hne)
  have e46 : (σ ∘ col) 22 ≠ (σ ∘ col) 45 := fun hne => h (22, 45) (by decide) (hσ hne)
  have e47 : (σ ∘ col) 22 ≠ (σ ∘ col) 47 := fun hne => h (22, 47) (by decide) (hσ hne)
  have e48 : (σ ∘ col) 22 ≠ (σ ∘ col) 48 := fun hne => h (22, 48) (by decide) (hσ hne)
  have e49 : (σ ∘ col) 23 ≠ (σ ∘ col) 29 := fun hne => h (23, 29) (by decide) (hσ hne)
  have e50 : (σ ∘ col) 23 ≠ (σ ∘ col) 34 := fun hne => h (23, 34) (by decide) (hσ hne)
  have e51 : (σ ∘ col) 23 ≠ (σ ∘ col) 37 := fun hne => h (23, 37) (by decide) (hσ hne)
  have e52 : (σ ∘ col) 23 ≠ (σ ∘ col) 42 := fun hne => h (23, 42) (by decide) (hσ hne)
  have e53 : (σ ∘ col) 24 ≠ (σ ∘ col) 49 := fun hne => h (24, 49) (by decide) (hσ hne)
  have e54 : (σ ∘ col) 26 ≠ (σ ∘ col) 45 := fun hne => h (26, 45) (by decide) (hσ hne)
  have e55 : (σ ∘ col) 28 ≠ (σ ∘ col) 36 := fun hne => h (28, 36) (by decide) (hσ hne)
  have e56 : (σ ∘ col) 28 ≠ (σ ∘ col) 48 := fun hne => h (28, 48) (by decide) (hσ hne)
  have e57 : (σ ∘ col) 35 ≠ (σ ∘ col) 49 := fun hne => h (35, 49) (by decide) (hσ hne)
  have e58 : (σ ∘ col) 36 ≠ (σ ∘ col) 49 := fun hne => h (36, 49) (by decide) (hσ hne)
  have e59 : (σ ∘ col) 44 ≠ (σ ∘ col) 48 := fun hne => h (44, 48) (by decide) (hσ hne)
  clear h h0 h1
  generalize σ ∘ col = d at *
  generalize d 1 = c1 at *
  generalize d 2 = c2 at *
  generalize d 3 = c3 at *
  generalize d 4 = c4 at *
  generalize d 6 = c6 at *
  generalize d 7 = c7 at *
  generalize d 8 = c8 at *
  generalize d 9 = c9 at *
  generalize d 10 = c10 at *
  generalize d 12 = c12 at *
  generalize d 15 = c15 at *
  generalize d 16 = c16 at *
  generalize d 20 = c20 at *
  generalize d 22 = c22 at *
  generalize d 23 = c23 at *
  generalize d 24 = c24 at *
  generalize d 25 = c25 at *
  generalize d 26 = c26 at *
  generalize d 28 = c28 at *
  generalize d 29 = c29 at *
  generalize d 34 = c34 at *
  generalize d 35 = c35 at *
  generalize d 36 = c36 at *
  generalize d 37 = c37 at *
  generalize d 38 = c38 at *
  generalize d 42 = c42 at *
  generalize d 44 = c44 at *
  generalize d 45 = c45 at *
  generalize d 47 = c47 at *
  generalize d 48 = c48 at *
  generalize d 49 = c49 at *
  subst ha hb
  try simp at *
  fin_cases c26
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c47
  try simp at *
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c48
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c42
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
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c42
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
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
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
  fin_cases c6
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c48
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c42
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
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c42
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
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c49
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
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c49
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
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c48
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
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
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c42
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
  fin_cases c42
  try simp at *
  fin_cases c7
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
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c42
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
  fin_cases c42
  try simp at *
  fin_cases c7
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
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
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
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  fin_cases c7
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
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c48
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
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
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c42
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
  fin_cases c42
  try simp at *
  fin_cases c7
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
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c42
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
  fin_cases c42
  try simp at *
  fin_cases c7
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
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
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
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  fin_cases c7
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
  fin_cases c16
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c47
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c48
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c42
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
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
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
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  try simp at *
  fin_cases c49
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
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c49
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
  fin_cases c2
  try simp at *
  try simp at *
  try simp at *
  fin_cases c45
  try simp at *
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c48
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c7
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
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  fin_cases c7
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
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  fin_cases c7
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
  fin_cases c3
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
  try simp at *
  fin_cases c42
  try simp at *
  fin_cases c23
  try simp at *
  try simp at *
  fin_cases c7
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
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c42
  try simp at *
  fin_cases c7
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
  fin_cases c45
  try simp at *
  try simp at *
  fin_cases c4
  try simp at *
  fin_cases c8
  try simp at *
  try simp at *
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c7
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c38
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c2
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c48
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c47
  try simp at *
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
  fin_cases c9
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c48
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c47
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
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c47
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c49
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c48
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c49
  try simp at *
  fin_cases c6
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
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c47
  try simp at *
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c49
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
  fin_cases c49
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
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c48
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c47
  try simp at *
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
  fin_cases c9
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c48
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c47
  try simp at *
  try simp at *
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
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c48
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c47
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
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c48
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c47
  try simp at *
  try simp at *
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
  fin_cases c20
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c48
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c9
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c47
  try simp at *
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
  fin_cases c9
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c48
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c44
  try simp at *
  fin_cases c12
  try simp at *
  try simp at *
  fin_cases c47
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  try simp at *
  fin_cases c7
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c48
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  fin_cases c23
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
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c49
  try simp at *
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
  fin_cases c47
  try simp at *
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  fin_cases c23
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
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c49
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
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c49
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
  fin_cases c38
  try simp at *
  try simp at *
  try simp at *
  fin_cases c47
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c48
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  fin_cases c23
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
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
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
  fin_cases c6
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c48
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  fin_cases c23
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
  try simp at *
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c49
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
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c49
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
  fin_cases c16
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c12
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c48
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c15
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
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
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
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c49
  try simp at *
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
  fin_cases c47
  try simp at *
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c15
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
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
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
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c49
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
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c49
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
  fin_cases c38
  try simp at *
  try simp at *
  try simp at *
  fin_cases c47
  try simp at *
  try simp at *
  try simp at *
  fin_cases c9
  try simp at *
  fin_cases c44
  try simp at *
  try simp at *
  try simp at *
  fin_cases c48
  try simp at *
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c6
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c15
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
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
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
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c25
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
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
  fin_cases c6
  try simp at *
  fin_cases c28
  try simp at *
  try simp at *
  try simp at *
  fin_cases c36
  try simp at *
  try simp at *
  fin_cases c49
  try simp at *
  try simp at *
  try simp at *
  fin_cases c35
  try simp at *
  try simp at *
  fin_cases c48
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c15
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
  fin_cases c37
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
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
  fin_cases c20
  try simp at *
  try simp at *
  try simp at *
  fin_cases c23
  try simp at *
  fin_cases c42
  try simp at *
  try simp at *
  try simp at *
  fin_cases c15
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c10
  try simp at *
  try simp at *
  fin_cases c49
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
  fin_cases c37
  try simp at *
  try simp at *
  try simp at *
  fin_cases c10
  try simp at *
  fin_cases c24
  try simp at *
  try simp at *
  fin_cases c34
  try simp at *
  try simp at *
  try simp at *
  fin_cases c3
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c24
  try simp at *
  fin_cases c49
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

def g3_L : List (ℕ × ℕ) := [(29, 11), (0, 11), (0, 32), (0, 43), (5, 19), (5, 21), (5, 33), (5, 41), (11, 13), (11, 40), (13, 17), (13, 32), (14, 21), (14, 27), (14, 33), (14, 50), (17, 29), (17, 31), (17, 43), (18, 19), (18, 21), (18, 46), (19, 27), (19, 50), (21, 40), (27, 46), (29, 30), (29, 39), (30, 32), (30, 43), (31, 32), (31, 40), (32, 39), (33, 46), (39, 40), (41, 46), (41, 50), (43, 46), (43, 50)]

set_option maxHeartbeats 0 in
theorem g3 : ∀ col : ℕ → Fin 3, (∀ e ∈ g3_L, col e.1 ≠ col e.2) → False := by
  intro col h
  obtain ⟨σ, hσ, h0, h1⟩ := perm3 (col 32) (col 0) (Ne.symm (h (0, 32) (by decide)))
  have ha : (σ ∘ col) 32 = 0 := h0
  have hb : (σ ∘ col) 0 = 1 := h1
  have e0 : (σ ∘ col) 29 ≠ (σ ∘ col) 11 := fun hne => h (29, 11) (by decide) (hσ hne)
  have e1 : (σ ∘ col) 0 ≠ (σ ∘ col) 11 := fun hne => h (0, 11) (by decide) (hσ hne)
  have e2 : (σ ∘ col) 0 ≠ (σ ∘ col) 32 := fun hne => h (0, 32) (by decide) (hσ hne)
  have e3 : (σ ∘ col) 0 ≠ (σ ∘ col) 43 := fun hne => h (0, 43) (by decide) (hσ hne)
  have e4 : (σ ∘ col) 5 ≠ (σ ∘ col) 19 := fun hne => h (5, 19) (by decide) (hσ hne)
  have e5 : (σ ∘ col) 5 ≠ (σ ∘ col) 21 := fun hne => h (5, 21) (by decide) (hσ hne)
  have e6 : (σ ∘ col) 5 ≠ (σ ∘ col) 33 := fun hne => h (5, 33) (by decide) (hσ hne)
  have e7 : (σ ∘ col) 5 ≠ (σ ∘ col) 41 := fun hne => h (5, 41) (by decide) (hσ hne)
  have e8 : (σ ∘ col) 11 ≠ (σ ∘ col) 13 := fun hne => h (11, 13) (by decide) (hσ hne)
  have e9 : (σ ∘ col) 11 ≠ (σ ∘ col) 40 := fun hne => h (11, 40) (by decide) (hσ hne)
  have e10 : (σ ∘ col) 13 ≠ (σ ∘ col) 17 := fun hne => h (13, 17) (by decide) (hσ hne)
  have e11 : (σ ∘ col) 13 ≠ (σ ∘ col) 32 := fun hne => h (13, 32) (by decide) (hσ hne)
  have e12 : (σ ∘ col) 14 ≠ (σ ∘ col) 21 := fun hne => h (14, 21) (by decide) (hσ hne)
  have e13 : (σ ∘ col) 14 ≠ (σ ∘ col) 27 := fun hne => h (14, 27) (by decide) (hσ hne)
  have e14 : (σ ∘ col) 14 ≠ (σ ∘ col) 33 := fun hne => h (14, 33) (by decide) (hσ hne)
  have e15 : (σ ∘ col) 14 ≠ (σ ∘ col) 50 := fun hne => h (14, 50) (by decide) (hσ hne)
  have e16 : (σ ∘ col) 17 ≠ (σ ∘ col) 29 := fun hne => h (17, 29) (by decide) (hσ hne)
  have e17 : (σ ∘ col) 17 ≠ (σ ∘ col) 31 := fun hne => h (17, 31) (by decide) (hσ hne)
  have e18 : (σ ∘ col) 17 ≠ (σ ∘ col) 43 := fun hne => h (17, 43) (by decide) (hσ hne)
  have e19 : (σ ∘ col) 18 ≠ (σ ∘ col) 19 := fun hne => h (18, 19) (by decide) (hσ hne)
  have e20 : (σ ∘ col) 18 ≠ (σ ∘ col) 21 := fun hne => h (18, 21) (by decide) (hσ hne)
  have e21 : (σ ∘ col) 18 ≠ (σ ∘ col) 46 := fun hne => h (18, 46) (by decide) (hσ hne)
  have e22 : (σ ∘ col) 19 ≠ (σ ∘ col) 27 := fun hne => h (19, 27) (by decide) (hσ hne)
  have e23 : (σ ∘ col) 19 ≠ (σ ∘ col) 50 := fun hne => h (19, 50) (by decide) (hσ hne)
  have e24 : (σ ∘ col) 21 ≠ (σ ∘ col) 40 := fun hne => h (21, 40) (by decide) (hσ hne)
  have e25 : (σ ∘ col) 27 ≠ (σ ∘ col) 46 := fun hne => h (27, 46) (by decide) (hσ hne)
  have e26 : (σ ∘ col) 29 ≠ (σ ∘ col) 30 := fun hne => h (29, 30) (by decide) (hσ hne)
  have e27 : (σ ∘ col) 29 ≠ (σ ∘ col) 39 := fun hne => h (29, 39) (by decide) (hσ hne)
  have e28 : (σ ∘ col) 30 ≠ (σ ∘ col) 32 := fun hne => h (30, 32) (by decide) (hσ hne)
  have e29 : (σ ∘ col) 30 ≠ (σ ∘ col) 43 := fun hne => h (30, 43) (by decide) (hσ hne)
  have e30 : (σ ∘ col) 31 ≠ (σ ∘ col) 32 := fun hne => h (31, 32) (by decide) (hσ hne)
  have e31 : (σ ∘ col) 31 ≠ (σ ∘ col) 40 := fun hne => h (31, 40) (by decide) (hσ hne)
  have e32 : (σ ∘ col) 32 ≠ (σ ∘ col) 39 := fun hne => h (32, 39) (by decide) (hσ hne)
  have e33 : (σ ∘ col) 33 ≠ (σ ∘ col) 46 := fun hne => h (33, 46) (by decide) (hσ hne)
  have e34 : (σ ∘ col) 39 ≠ (σ ∘ col) 40 := fun hne => h (39, 40) (by decide) (hσ hne)
  have e35 : (σ ∘ col) 41 ≠ (σ ∘ col) 46 := fun hne => h (41, 46) (by decide) (hσ hne)
  have e36 : (σ ∘ col) 41 ≠ (σ ∘ col) 50 := fun hne => h (41, 50) (by decide) (hσ hne)
  have e37 : (σ ∘ col) 43 ≠ (σ ∘ col) 46 := fun hne => h (43, 46) (by decide) (hσ hne)
  have e38 : (σ ∘ col) 43 ≠ (σ ∘ col) 50 := fun hne => h (43, 50) (by decide) (hσ hne)
  clear h h0 h1
  generalize σ ∘ col = d at *
  generalize d 0 = c0 at *
  generalize d 5 = c5 at *
  generalize d 11 = c11 at *
  generalize d 13 = c13 at *
  generalize d 14 = c14 at *
  generalize d 17 = c17 at *
  generalize d 18 = c18 at *
  generalize d 19 = c19 at *
  generalize d 21 = c21 at *
  generalize d 27 = c27 at *
  generalize d 29 = c29 at *
  generalize d 30 = c30 at *
  generalize d 31 = c31 at *
  generalize d 32 = c32 at *
  generalize d 33 = c33 at *
  generalize d 39 = c39 at *
  generalize d 40 = c40 at *
  generalize d 41 = c41 at *
  generalize d 43 = c43 at *
  generalize d 46 = c46 at *
  generalize d 50 = c50 at *
  subst ha hb
  try simp at *
  fin_cases c43
  try simp at *
  fin_cases c46
  try simp at *
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c40
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c40
  try simp at *
  try simp at *
  try simp at *
  fin_cases c39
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
  fin_cases c17
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c40
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  try simp at *
  fin_cases c50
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
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c50
  try simp at *
  try simp at *
  fin_cases c19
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
  fin_cases c18
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  try simp at *
  fin_cases c50
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c19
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
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c50
  try simp at *
  try simp at *
  fin_cases c14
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
  fin_cases c11
  try simp at *
  fin_cases c17
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  try simp at *
  fin_cases c40
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c40
  try simp at *
  try simp at *
  try simp at *
  fin_cases c39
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
  fin_cases c17
  try simp at *
  try simp at *
  try simp at *
  fin_cases c31
  try simp at *
  try simp at *
  fin_cases c40
  try simp at *
  fin_cases c21
  try simp at *
  try simp at *
  fin_cases c18
  try simp at *
  fin_cases c5
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  fin_cases c50
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c19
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
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c50
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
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
  fin_cases c5
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  fin_cases c50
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
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c50
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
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
  fin_cases c30
  try simp at *
  try simp at *
  fin_cases c46
  try simp at *
  fin_cases c11
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  fin_cases c40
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
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  fin_cases c50
  try simp at *
  fin_cases c19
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
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  fin_cases c50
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
  fin_cases c5
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c50
  try simp at *
  fin_cases c14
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
  fin_cases c33
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  try simp at *
  fin_cases c50
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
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
  fin_cases c29
  try simp at *
  fin_cases c17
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
  fin_cases c11
  try simp at *
  fin_cases c29
  try simp at *
  try simp at *
  try simp at *
  fin_cases c39
  try simp at *
  try simp at *
  fin_cases c40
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
  fin_cases c18
  try simp at *
  try simp at *
  try simp at *
  fin_cases c5
  try simp at *
  try simp at *
  fin_cases c19
  try simp at *
  fin_cases c50
  try simp at *
  try simp at *
  fin_cases c14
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
  fin_cases c33
  try simp at *
  fin_cases c41
  try simp at *
  fin_cases c50
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c19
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
  fin_cases c5
  try simp at *
  fin_cases c33
  try simp at *
  try simp at *
  try simp at *
  fin_cases c14
  try simp at *
  fin_cases c50
  try simp at *
  try simp at *
  fin_cases c19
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
  fin_cases c33
  try simp at *
  fin_cases c14
  try simp at *
  try simp at *
  try simp at *
  fin_cases c27
  try simp at *
  fin_cases c19
  try simp at *
  try simp at *
  fin_cases c41
  try simp at *
  fin_cases c50
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
  try simp at *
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
  fin_cases c17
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

theorem g1 : ∀ col : ℕ → Fin 3, (∀ e ∈ g1_L, col e.1 ≠ col e.2) → False := by
  intro col h
  have s1 : ∀ e ∈ g2_L.tail, e ∈ g1_L := by decide
  have s2 : ∀ e ∈ g3_L.tail, e ∈ g1_L := by decide
  have a1 : col 29 = col 7 := by
    by_contra hne
    exact g2 col (fun e he => by
      rcases List.mem_cons.mp he with rfl | he2
      · exact hne
      · exact h e (s1 e he2))
  have a2 : col 29 = col 11 := by
    by_contra hne
    exact g3 col (fun e he => by
      rcases List.mem_cons.mp he with rfl | he2
      · exact hne
      · exact h e (s2 e he2))
  exact h (7, 11) (by decide) (a1.symm.trans a2)

end PEqualNP.Outside.L_lib_27605_aux

theorem PEqualNP.Outside.L_lib_27605 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 11), (0, 32), (0, 43), (1, 22), (1, 26), (1, 44), (2, 4), (2, 22), (2, 42), (3, 22), (3, 24), (3, 34), (4, 7), (4, 8), (4, 45), (5, 19), (5, 21), (5, 33), (5, 41), (6, 20), (6, 25), (6, 28), (6, 49), (7, 11), (7, 16), (7, 42), (8, 16), (8, 26), (8, 38), (9, 25), (9, 28), (9, 44), (9, 47), (10, 24), (10, 34), (10, 35), (10, 37), (11, 13), (11, 40), (12, 26), (12, 38), (12, 44), (12, 47), (13, 17), (13, 32), (14, 21), (14, 27), (14, 33), (14, 50), (15, 22), (15, 34), (15, 42), (16, 22), (17, 29), (17, 31), (17, 43), (18, 19), (18, 21), (18, 46), (19, 27), (19, 50), (20, 22), (20, 24), (21, 40), (22, 25), (22, 29), (22, 35), (22, 36), (22, 37), (22, 38), (22, 45), (22, 47), (22, 48), (23, 29), (23, 34), (23, 37), (23, 42), (24, 49), (26, 45), (27, 46), (28, 36), (28, 48), (29, 30), (29, 39), (30, 32), (30, 43), (31, 32), (31, 40), (32, 39), (33, 46), (35, 49), (36, 49), (39, 40), (41, 46), (41, 50), (43, 46), (43, 50), (44, 48)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact fun ⟨col, h⟩ => PEqualNP.Outside.L_lib_27605_aux.g1 col h
