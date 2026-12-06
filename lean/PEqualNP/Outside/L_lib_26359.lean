import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26359 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 3), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 4), (3, 7), (4, 5), (4, 6), (4, 9), (5, 8), (5, 9), (6, 7), (6, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩

  have key :
      ∀ a6 : Fin 3,
      ∀ a9 : Fin 3, a6 ≠ a9 →
      ∀ a1 : Fin 3, a6 ≠ a1 → a9 ≠ a1 →
      ∀ a4 : Fin 3, a6 ≠ a4 → a9 ≠ a4 →
      ∀ a2 : Fin 3, a6 ≠ a2 → a9 ≠ a2 →
      ∀ a5 : Fin 3, a4 ≠ a5 → a9 ≠ a5 →
      ∀ a7 : Fin 3, a1 ≠ a7 → a6 ≠ a7 →
      ∀ a3 : Fin 3, a4 ≠ a3 → a7 ≠ a3 →
      ∀ a0 : Fin 3, a2 ≠ a0 → a3 ≠ a0 →
      ∀ a8 : Fin 3, a0 ≠ a8 → a1 ≠ a8 → a5 ≠ a8 →
      False := by
    decide +kernel
  have h : ∀ a b : ℕ, (a, b) ∈ [(0, 2), (0, 3), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 4), (3, 7), (4, 5), (4, 6), (4, 9), (5, 8), (5, 9), (6, 7), (6, 9)] → col a ≠ col b :=
    fun a b hm => hcol (a, b) hm
  exact key (col 6)
    (col 9) (h 6 9 (by simp))
    (col 1) ((h 1 6 (by simp)).symm) ((h 1 9 (by simp)).symm)
    (col 4) ((h 4 6 (by simp)).symm) ((h 4 9 (by simp)).symm)
    (col 2) ((h 2 6 (by simp)).symm) ((h 2 9 (by simp)).symm)
    (col 5) (h 4 5 (by simp)) ((h 5 9 (by simp)).symm)
    (col 7) (h 1 7 (by simp)) (h 6 7 (by simp))
    (col 3) ((h 3 4 (by simp)).symm) ((h 3 7 (by simp)).symm)
    (col 0) ((h 0 2 (by simp)).symm) ((h 0 3 (by simp)).symm)
    (col 8) (h 0 8 (by simp)) (h 1 8 (by simp)) (h 5 8 (by simp))
