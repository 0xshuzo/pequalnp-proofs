import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26358 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 4), (0, 8), (0, 9), (1, 3), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 9), (3, 4), (3, 6), (4, 6), (4, 7), (5, 7), (5, 8), (5, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩

  have key :
      ∀ a0 : Fin 3,
      ∀ a4 : Fin 3, a0 ≠ a4 →
      ∀ a3 : Fin 3, a0 ≠ a3 → a4 ≠ a3 →
      ∀ a6 : Fin 3, a3 ≠ a6 → a4 ≠ a6 →
      ∀ a2 : Fin 3, a4 ≠ a2 → a6 ≠ a2 →
      ∀ a7 : Fin 3, a2 ≠ a7 → a4 ≠ a7 →
      ∀ a1 : Fin 3, a3 ≠ a1 → a7 ≠ a1 →
      ∀ a8 : Fin 3, a0 ≠ a8 → a1 ≠ a8 →
      ∀ a5 : Fin 3, a7 ≠ a5 → a8 ≠ a5 →
      ∀ a9 : Fin 3, a0 ≠ a9 → a2 ≠ a9 → a5 ≠ a9 →
      False := by
    decide +kernel
  have h : ∀ a b : ℕ, (a, b) ∈ [(0, 3), (0, 4), (0, 8), (0, 9), (1, 3), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 9), (3, 4), (3, 6), (4, 6), (4, 7), (5, 7), (5, 8), (5, 9)] → col a ≠ col b :=
    fun a b hm => hcol (a, b) hm
  exact key (col 0)
    (col 4) (h 0 4 (by simp))
    (col 3) (h 0 3 (by simp)) ((h 3 4 (by simp)).symm)
    (col 6) (h 3 6 (by simp)) (h 4 6 (by simp))
    (col 2) ((h 2 4 (by simp)).symm) ((h 2 6 (by simp)).symm)
    (col 7) (h 2 7 (by simp)) (h 4 7 (by simp))
    (col 1) ((h 1 3 (by simp)).symm) ((h 1 7 (by simp)).symm)
    (col 8) (h 0 8 (by simp)) (h 1 8 (by simp))
    (col 5) ((h 5 7 (by simp)).symm) ((h 5 8 (by simp)).symm)
    (col 9) (h 0 9 (by simp)) (h 2 9 (by simp)) (h 5 9 (by simp))
