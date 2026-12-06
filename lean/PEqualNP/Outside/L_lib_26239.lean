import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26239 :
    ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 8), (0, 9), (1, 3), (1, 8), (1, 9), (2, 4), (2, 6), (3, 5), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7), (6, 9), (7, 9), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Fin 3, ((v0 != v2) && (v0 != v8) && (v0 != v9) && (v1 != v3) && (v1 != v8) && (v1 != v9) && (v2 != v4) && (v2 != v6) && (v3 != v5) && (v3 != v7) && (v4 != v6) && (v4 != v7) && (v5 != v6) && (v5 != v7) && (v6 != v7) && (v6 != v9) && (v7 != v9) && (v8 != v9)) = false := by decide +kernel
  have hk := key (col 0) (col 1) (col 2) (col 3) (col 4) (col 5) (col 6) (col 7) (col 8) (col 9)
  have h0_2 : col 0 ≠ col 2 := h (0, 2) (by simp)
  have h0_8 : col 0 ≠ col 8 := h (0, 8) (by simp)
  have h0_9 : col 0 ≠ col 9 := h (0, 9) (by simp)
  have h1_3 : col 1 ≠ col 3 := h (1, 3) (by simp)
  have h1_8 : col 1 ≠ col 8 := h (1, 8) (by simp)
  have h1_9 : col 1 ≠ col 9 := h (1, 9) (by simp)
  have h2_4 : col 2 ≠ col 4 := h (2, 4) (by simp)
  have h2_6 : col 2 ≠ col 6 := h (2, 6) (by simp)
  have h3_5 : col 3 ≠ col 5 := h (3, 5) (by simp)
  have h3_7 : col 3 ≠ col 7 := h (3, 7) (by simp)
  have h4_6 : col 4 ≠ col 6 := h (4, 6) (by simp)
  have h4_7 : col 4 ≠ col 7 := h (4, 7) (by simp)
  have h5_6 : col 5 ≠ col 6 := h (5, 6) (by simp)
  have h5_7 : col 5 ≠ col 7 := h (5, 7) (by simp)
  have h6_7 : col 6 ≠ col 7 := h (6, 7) (by simp)
  have h6_9 : col 6 ≠ col 9 := h (6, 9) (by simp)
  have h7_9 : col 7 ≠ col 9 := h (7, 9) (by simp)
  have h8_9 : col 8 ≠ col 9 := h (8, 9) (by simp)
  simp [bne_iff_ne, h0_2, h0_8, h0_9, h1_3, h1_8, h1_9, h2_4, h2_6, h3_5, h3_7, h4_6, h4_7, h5_6, h5_7, h6_7, h6_9, h7_9, h8_9] at hk
