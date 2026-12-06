import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_27182 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 6), (0, 8), (0, 17), (1, 2), (1, 9), (1, 11), (1, 16), (2, 9), (2, 13), (2, 16), (3, 6), (3, 8), (3, 18), (4, 14), (4, 15), (4, 18), (5, 8), (5, 17), (5, 18), (6, 10), (6, 17), (7, 10), (7, 11), (7, 12), (7, 13), (9, 11), (9, 13), (10, 14), (11, 18), (12, 14), (12, 15), (13, 15), (13, 18), (15, 16), (15, 18), (16, 18), (17, 18)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩

  have key :
      ∀ a13 : Fin 3,
      ∀ a18 : Fin 3, a13 ≠ a18 →
      ∀ a15 : Fin 3, a13 ≠ a15 → a18 ≠ a15 →
      ∀ a16 : Fin 3, a15 ≠ a16 → a18 ≠ a16 →
      ∀ a2 : Fin 3, a13 ≠ a2 → a16 ≠ a2 →
      ∀ a1 : Fin 3, a2 ≠ a1 → a16 ≠ a1 →
      ∀ a9 : Fin 3, a1 ≠ a9 → a2 ≠ a9 → a13 ≠ a9 →
      ∀ a11 : Fin 3, a1 ≠ a11 → a9 ≠ a11 → a18 ≠ a11 →
      ∀ a7 : Fin 3, a11 ≠ a7 → a13 ≠ a7 →
      ∀ a4 : Fin 3, a15 ≠ a4 → a18 ≠ a4 →
      ∀ a12 : Fin 3, a7 ≠ a12 → a15 ≠ a12 →
      ∀ a14 : Fin 3, a4 ≠ a14 → a12 ≠ a14 →
      ∀ a10 : Fin 3, a7 ≠ a10 → a14 ≠ a10 →
      ∀ a6 : Fin 3, a10 ≠ a6 →
      ∀ a17 : Fin 3, a6 ≠ a17 → a18 ≠ a17 →
      ∀ a0 : Fin 3, a6 ≠ a0 → a17 ≠ a0 →
      ∀ a3 : Fin 3, a6 ≠ a3 → a18 ≠ a3 →
      ∀ a5 : Fin 3, a17 ≠ a5 → a18 ≠ a5 →
      ∀ a8 : Fin 3, a0 ≠ a8 → a3 ≠ a8 → a5 ≠ a8 →
      False := by
    set_option synthInstance.maxSize 1000000 in set_option synthInstance.maxHeartbeats 2000000 in set_option maxRecDepth 100000 in decide +kernel
  have h : ∀ a b : ℕ, (a, b) ∈ [(0, 6), (0, 8), (0, 17), (1, 2), (1, 9), (1, 11), (1, 16), (2, 9), (2, 13), (2, 16), (3, 6), (3, 8), (3, 18), (4, 14), (4, 15), (4, 18), (5, 8), (5, 17), (5, 18), (6, 10), (6, 17), (7, 10), (7, 11), (7, 12), (7, 13), (9, 11), (9, 13), (10, 14), (11, 18), (12, 14), (12, 15), (13, 15), (13, 18), (15, 16), (15, 18), (16, 18), (17, 18)] → col a ≠ col b :=
    fun a b hm => hcol (a, b) hm
  exact key (col 13)
    (col 18) (h 13 18 (by simp))
    (col 15) (h 13 15 (by simp)) ((h 15 18 (by simp)).symm)
    (col 16) (h 15 16 (by simp)) ((h 16 18 (by simp)).symm)
    (col 2) ((h 2 13 (by simp)).symm) ((h 2 16 (by simp)).symm)
    (col 1) ((h 1 2 (by simp)).symm) ((h 1 16 (by simp)).symm)
    (col 9) (h 1 9 (by simp)) (h 2 9 (by simp)) ((h 9 13 (by simp)).symm)
    (col 11) (h 1 11 (by simp)) (h 9 11 (by simp)) ((h 11 18 (by simp)).symm)
    (col 7) ((h 7 11 (by simp)).symm) ((h 7 13 (by simp)).symm)
    (col 4) ((h 4 15 (by simp)).symm) ((h 4 18 (by simp)).symm)
    (col 12) (h 7 12 (by simp)) ((h 12 15 (by simp)).symm)
    (col 14) (h 4 14 (by simp)) (h 12 14 (by simp))
    (col 10) (h 7 10 (by simp)) ((h 10 14 (by simp)).symm)
    (col 6) ((h 6 10 (by simp)).symm)
    (col 17) (h 6 17 (by simp)) ((h 17 18 (by simp)).symm)
    (col 0) ((h 0 6 (by simp)).symm) ((h 0 17 (by simp)).symm)
    (col 3) ((h 3 6 (by simp)).symm) ((h 3 18 (by simp)).symm)
    (col 5) ((h 5 17 (by simp)).symm) ((h 5 18 (by simp)).symm)
    (col 8) (h 0 8 (by simp)) (h 3 8 (by simp)) (h 5 8 (by simp))
