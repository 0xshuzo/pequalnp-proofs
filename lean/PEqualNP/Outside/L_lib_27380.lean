import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27380

set_option synthInstance.maxSize 100000 in
theorem A :
    ∀ c1 : Fin 3, ∀ c17 : Fin 3, c1 ≠ c17 → ∀ c4 : Fin 3, c4 ≠ c17 → ∀ c18 : Fin 3, c1 ≠ c18 →
    c4 ≠ c18 → ∀ c9 : Fin 3, c9 ≠ c18 → ∀ c15 : Fin 3, c4 ≠ c15 → c9 ≠ c15 → ∀ c11 : Fin 3,
    c1 ≠ c11 → ∀ c7 : Fin 3, c7 ≠ c17 → c7 ≠ c11 → ∀ c5 : Fin 3, c5 ≠ c7 → ∀ c2 : Fin 3,
    c2 ≠ c9 → c2 ≠ c5 → ∀ c25 : Fin 3, c15 ≠ c25 → c2 ≠ c25 → ∀ c21 : Fin 3, c11 ≠ c21 →
    c5 ≠ c21 → c21 ≠ c25 → ∀ c13 : Fin 3, c11 ≠ c13 → c13 ≠ c25 → ∀ c26 : Fin 3, c1 ≠ c26 →
    c13 ≠ c26 → ∀ c20 : Fin 3, c18 ≠ c20 → c20 ≠ c26 → ∀ c30 : Fin 3, c9 ≠ c30 → c5 ≠ c30 →
    c20 ≠ c30 → ∀ c27 : Fin 3, c15 ≠ c27 → c13 ≠ c27 → ∀ c14 : Fin 3, c4 ≠ c14 → c14 ≠ c27 →
    ∀ c28 : Fin 3, c17 ≠ c28 → c5 ≠ c28 → c14 ≠ c28 → ∀ c22 : Fin 3, c22 ≠ c26 → c22 ≠ c27 →
    ∀ c0 : Fin 3, c0 ≠ c5 → c0 ≠ c14 → c0 ≠ c22 → ∀ c24 : Fin 3, c5 ≠ c24 → c20 ≠ c24 →
    c22 ≠ c24 → False := by
  decide +kernel

set_option synthInstance.maxSize 100000 in
theorem B :
    ∀ c6 : Fin 3, ∀ c8 : Fin 3, c6 ≠ c8 → ∀ c31 : Fin 3, c6 ≠ c31 → ∀ c5 : Fin 3, c5 ≠ c8 →
    c5 ≠ c31 → ∀ c3 : Fin 3, c3 ≠ c6 → ∀ c10 : Fin 3, c5 ≠ c10 → c3 ≠ c10 → ∀ c16 : Fin 3,
    c8 ≠ c16 → c3 ≠ c16 → ∀ c23 : Fin 3, c23 ≠ c31 → c10 ≠ c23 → c16 ≠ c23 → ∀ c29 : Fin 3,
    c8 ≠ c29 → c10 ≠ c29 → ∀ c12 : Fin 3, c12 ≠ c31 → c3 ≠ c12 → c12 ≠ c29 → ∀ c19 : Fin 3,
    c19 ≠ c31 → c16 ≠ c19 → c19 ≠ c29 → False := by
  decide +kernel

end PEqualNP.Outside.L_lib_27380

theorem PEqualNP.Outside.L_lib_27380 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 5), (0, 14), (0, 22), (1, 11), (1, 17), (1, 18), (1, 26), (2, 9), (2, 25), (2, 31), (3, 6), (3, 10), (3, 12), (3, 16), (4, 14), (4, 15), (4, 17), (4, 18), (5, 7), (5, 8), (5, 10), (5, 21), (5, 24), (5, 28), (5, 30), (6, 8), (6, 31), (7, 11), (7, 17), (8, 16), (8, 29), (9, 15), (9, 18), (9, 30), (10, 23), (10, 29), (11, 13), (11, 21), (12, 29), (12, 31), (13, 25), (13, 26), (13, 27), (14, 27), (14, 28), (15, 25), (15, 27), (16, 19), (16, 23), (17, 28), (18, 20), (19, 29), (19, 31), (20, 24), (20, 26), (20, 30), (21, 25), (22, 24), (22, 26), (22, 27), (23, 31)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have hA : col 5 = col 2 := by
    by_contra hne
    exact PEqualNP.Outside.L_lib_27380.A
      (col 1) (col 17) (h (1, 17) (by simp)) (col 4) (h (4, 17) (by simp)) (col 18)
      (h (1, 18) (by simp)) (h (4, 18) (by simp)) (col 9) (h (9, 18) (by simp)) (col 15)
      (h (4, 15) (by simp)) (h (9, 15) (by simp)) (col 11) (h (1, 11) (by simp)) (col 7)
      (h (7, 17) (by simp)) (h (7, 11) (by simp)) (col 5) (h (5, 7) (by simp)) (col 2)
      (h (2, 9) (by simp)) (fun e => hne e.symm) (col 25) (h (15, 25) (by simp))
      (h (2, 25) (by simp)) (col 21) (h (11, 21) (by simp)) (h (5, 21) (by simp))
      (h (21, 25) (by simp)) (col 13) (h (11, 13) (by simp)) (h (13, 25) (by simp)) (col 26)
      (h (1, 26) (by simp)) (h (13, 26) (by simp)) (col 20) (h (18, 20) (by simp))
      (h (20, 26) (by simp)) (col 30) (h (9, 30) (by simp)) (h (5, 30) (by simp))
      (h (20, 30) (by simp)) (col 27) (h (15, 27) (by simp)) (h (13, 27) (by simp)) (col 14)
      (h (4, 14) (by simp)) (h (14, 27) (by simp)) (col 28) (h (17, 28) (by simp))
      (h (5, 28) (by simp)) (h (14, 28) (by simp)) (col 22) (h (22, 26) (by simp))
      (h (22, 27) (by simp)) (col 0) (h (0, 5) (by simp)) (h (0, 14) (by simp))
      (h (0, 22) (by simp)) (col 24) (h (5, 24) (by simp)) (h (20, 24) (by simp))
      (h (22, 24) (by simp))
  have hB : col 5 = col 31 := by
    by_contra hne
    exact PEqualNP.Outside.L_lib_27380.B
      (col 6) (col 8) (h (6, 8) (by simp)) (col 31) (h (6, 31) (by simp)) (col 5)
      (h (5, 8) (by simp)) hne (col 3) (h (3, 6) (by simp)) (col 10) (h (5, 10) (by simp))
      (h (3, 10) (by simp)) (col 16) (h (8, 16) (by simp)) (h (3, 16) (by simp)) (col 23)
      (h (23, 31) (by simp)) (h (10, 23) (by simp)) (h (16, 23) (by simp)) (col 29)
      (h (8, 29) (by simp)) (h (10, 29) (by simp)) (col 12) (h (12, 31) (by simp))
      (h (3, 12) (by simp)) (h (12, 29) (by simp)) (col 19) (h (19, 31) (by simp))
      (h (16, 19) (by simp)) (h (19, 29) (by simp))
  exact h (2, 31) (by simp) (hA.symm.trans hB)
