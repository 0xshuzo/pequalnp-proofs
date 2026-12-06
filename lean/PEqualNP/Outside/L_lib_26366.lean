import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26366 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 6), (1, 8), (2, 3), (2, 6), (3, 4), (3, 8), (4, 7), (5, 7), (5, 8), (6, 9), (7, 9), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩

  have key : ∀ a0 a2 : Fin 3, a0 ≠ a2 →
      ∀ a3 : Fin 3, a0 ≠ a3 → a2 ≠ a3 →
      ∀ a4 : Fin 3, a0 ≠ a4 → a3 ≠ a4 →
      ∀ a1 : Fin 3, a1 ≠ a3 → a1 ≠ a4 →
      ∀ a5 : Fin 3, a0 ≠ a5 →
      ∀ a6 : Fin 3, a1 ≠ a6 → a2 ≠ a6 →
      ∀ a7 : Fin 3, a4 ≠ a7 → a5 ≠ a7 →
      ∀ a8 : Fin 3, a1 ≠ a8 → a3 ≠ a8 → a5 ≠ a8 →
      ∀ a9 : Fin 3, a6 ≠ a9 → a7 ≠ a9 → a8 ≠ a9 → False := by
    decide +kernel
  have h : ∀ a b : ℕ, (a, b) ∈ [(0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 6), (1, 8), (2, 3), (2, 6),
      (3, 4), (3, 8), (4, 7), (5, 7), (5, 8), (6, 9), (7, 9), (8, 9)] → col a ≠ col b :=
    fun a b hm => hcol (a, b) hm
  exact key (col 0) (col 2) (h 0 2 (by simp))
    (col 3) (h 0 3 (by simp)) (h 2 3 (by simp))
    (col 4) (h 0 4 (by simp)) (h 3 4 (by simp))
    (col 1) (h 1 3 (by simp)) (h 1 4 (by simp))
    (col 5) (h 0 5 (by simp))
    (col 6) (h 1 6 (by simp)) (h 2 6 (by simp))
    (col 7) (h 4 7 (by simp)) (h 5 7 (by simp))
    (col 8) (h 1 8 (by simp)) (h 3 8 (by simp)) (h 5 8 (by simp))
    (col 9) (h 6 9 (by simp)) (h 7 9 (by simp)) (h 8 9 (by simp))
