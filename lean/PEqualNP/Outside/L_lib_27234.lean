import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_27234 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 13), (0, 14), (0, 19), (0, 22), (1, 2), (1, 9), (1, 12), (1, 15), (1, 19), (2, 9), (2, 15), (3, 4), (3, 5), (3, 19), (4, 5), (4, 9), (5, 8), (6, 17), (6, 18), (6, 19), (6, 22), (7, 8), (7, 10), (7, 14), (7, 16), (7, 17), (7, 21), (7, 22), (8, 13), (10, 11), (10, 13), (11, 17), (11, 18), (11, 20), (12, 15), (12, 19), (13, 20), (14, 20), (16, 18), (16, 20), (18, 21), (19, 21)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩

  have key :
      ∀ a1 : Fin 3,
      ∀ a19 : Fin 3, a1 ≠ a19 →
      ∀ a12 : Fin 3, a1 ≠ a12 → a19 ≠ a12 →
      ∀ a15 : Fin 3, a1 ≠ a15 → a12 ≠ a15 →
      ∀ a2 : Fin 3, a1 ≠ a2 → a15 ≠ a2 →
      ∀ a9 : Fin 3, a1 ≠ a9 → a2 ≠ a9 →
      ∀ a0 : Fin 3, a19 ≠ a0 →
      ∀ a6 : Fin 3, a19 ≠ a6 →
      ∀ a22 : Fin 3, a0 ≠ a22 → a6 ≠ a22 →
      ∀ a7 : Fin 3, a22 ≠ a7 →
      ∀ a14 : Fin 3, a0 ≠ a14 → a7 ≠ a14 →
      ∀ a17 : Fin 3, a6 ≠ a17 → a7 ≠ a17 →
      ∀ a21 : Fin 3, a7 ≠ a21 → a19 ≠ a21 →
      ∀ a18 : Fin 3, a6 ≠ a18 → a21 ≠ a18 →
      ∀ a11 : Fin 3, a17 ≠ a11 → a18 ≠ a11 →
      ∀ a20 : Fin 3, a11 ≠ a20 → a14 ≠ a20 →
      ∀ a16 : Fin 3, a7 ≠ a16 → a18 ≠ a16 → a20 ≠ a16 →
      ∀ a13 : Fin 3, a0 ≠ a13 → a20 ≠ a13 →
      ∀ a10 : Fin 3, a7 ≠ a10 → a11 ≠ a10 → a13 ≠ a10 →
      ∀ a8 : Fin 3, a7 ≠ a8 → a13 ≠ a8 →
      ∀ a3 : Fin 3, a19 ≠ a3 →
      ∀ a4 : Fin 3, a3 ≠ a4 → a9 ≠ a4 →
      ∀ a5 : Fin 3, a3 ≠ a5 → a4 ≠ a5 → a8 ≠ a5 →
      False := by
    set_option synthInstance.maxSize 1000000 in set_option synthInstance.maxHeartbeats 2000000 in set_option maxRecDepth 100000 in decide +kernel
  have h : ∀ a b : ℕ, (a, b) ∈ [(0, 13), (0, 14), (0, 19), (0, 22), (1, 2), (1, 9), (1, 12), (1, 15), (1, 19), (2, 9), (2, 15), (3, 4), (3, 5), (3, 19), (4, 5), (4, 9), (5, 8), (6, 17), (6, 18), (6, 19), (6, 22), (7, 8), (7, 10), (7, 14), (7, 16), (7, 17), (7, 21), (7, 22), (8, 13), (10, 11), (10, 13), (11, 17), (11, 18), (11, 20), (12, 15), (12, 19), (13, 20), (14, 20), (16, 18), (16, 20), (18, 21), (19, 21)] → col a ≠ col b :=
    fun a b hm => hcol (a, b) hm
  exact key (col 1)
    (col 19) (h 1 19 (by simp))
    (col 12) (h 1 12 (by simp)) ((h 12 19 (by simp)).symm)
    (col 15) (h 1 15 (by simp)) (h 12 15 (by simp))
    (col 2) (h 1 2 (by simp)) ((h 2 15 (by simp)).symm)
    (col 9) (h 1 9 (by simp)) (h 2 9 (by simp))
    (col 0) ((h 0 19 (by simp)).symm)
    (col 6) ((h 6 19 (by simp)).symm)
    (col 22) (h 0 22 (by simp)) (h 6 22 (by simp))
    (col 7) ((h 7 22 (by simp)).symm)
    (col 14) (h 0 14 (by simp)) (h 7 14 (by simp))
    (col 17) (h 6 17 (by simp)) (h 7 17 (by simp))
    (col 21) (h 7 21 (by simp)) (h 19 21 (by simp))
    (col 18) (h 6 18 (by simp)) ((h 18 21 (by simp)).symm)
    (col 11) ((h 11 17 (by simp)).symm) ((h 11 18 (by simp)).symm)
    (col 20) (h 11 20 (by simp)) (h 14 20 (by simp))
    (col 16) (h 7 16 (by simp)) ((h 16 18 (by simp)).symm) ((h 16 20 (by simp)).symm)
    (col 13) (h 0 13 (by simp)) ((h 13 20 (by simp)).symm)
    (col 10) (h 7 10 (by simp)) ((h 10 11 (by simp)).symm) ((h 10 13 (by simp)).symm)
    (col 8) (h 7 8 (by simp)) ((h 8 13 (by simp)).symm)
    (col 3) ((h 3 19 (by simp)).symm)
    (col 4) (h 3 4 (by simp)) ((h 4 9 (by simp)).symm)
    (col 5) (h 3 5 (by simp)) (h 4 5 (by simp)) ((h 5 8 (by simp)).symm)
