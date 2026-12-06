import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27306

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem L_lib_27306_aux :
    ∀ c25 : Fin 3, c25 = 0 → ∀ c17 : Fin 3, c17 = 1 → c17 ≠ c25 → ∀ c7 : Fin 3, c7 ≠ c17 → c7 ≠ c25 → ∀ c24 : Fin
    3, c7 ≠ c24 → c17 ≠ c24 → ∀ c15 : Fin 3, c7 ≠ c15 → c15 ≠ c24 → ∀ c16 : Fin 3, c15 ≠ c16 →
    c16 ≠ c25 → ∀ c1 : Fin 3, c1 ≠ c16 → c1 ≠ c17 → ∀ c20 : Fin 3, c20 ≠ c24 → ∀ c3 : Fin 3, c1
    ≠ c3 → ∀ c11 : Fin 3, c1 ≠ c11 → ∀ c22 : Fin 3, c3 ≠ c22 → c11 ≠ c22 → ∀ c26 : Fin 3, c20 ≠
    c26 → c22 ≠ c26 → ∀ c18 : Fin 3, c18 ≠ c20 → c18 ≠ c22 → ∀ c12 : Fin 3, c11 ≠ c12 → c12 ≠
    c18 → ∀ c0 : Fin 3, c0 ≠ c1 → c0 ≠ c18 → ∀ c14 : Fin 3, c11 ≠ c14 → c14 ≠ c20 → ∀ c23 : Fin
    3, c0 ≠ c23 → c3 ≠ c23 → ∀ c21 : Fin 3, c3 ≠ c21 → c21 ≠ c26 → ∀ c13 : Fin 3, c0 ≠ c13 →
    c12 ≠ c13 → ∀ c10 : Fin 3, c10 ≠ c14 → c10 ≠ c26 → ∀ c8 : Fin 3, c8 ≠ c12 → c8 ≠ c14 → ∀ c9
    : Fin 3, c8 ≠ c9 → c9 ≠ c10 → ∀ c4 : Fin 3, c4 ≠ c21 → c4 ≠ c23 → ∀ c6 : Fin 3, c4 ≠ c6 →
    c6 ≠ c9 → ∀ c19 : Fin 3, c6 ≠ c19 → c13 ≠ c19 → c19 ≠ c23 → ∀ c2 : Fin 3, c2 ≠ c6 → c2 ≠ c8
    → c2 ≠ c13 → ∀ c5 : Fin 3, c5 ≠ c6 → c5 ≠ c10 → c5 ≠ c21 → False := by
  decide +kernel

theorem L_lib_27306_perm : ∀ a b x y : Fin 3, a ≠ b → x ≠ y →
    (x - a) * (b - a) ≠ (y - a) * (b - a) := by
  decide

theorem L_lib_27306_p0 : ∀ a b : Fin 3, (a - a) * (b - a) = 0 := by
  decide

theorem L_lib_27306_p1 : ∀ a b : Fin 3, a ≠ b → (b - a) * (b - a) = 1 := by
  decide

end PEqualNP.Outside.L_lib_27306

theorem PEqualNP.Outside.L_lib_27306 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 13), (0, 18), (0, 23), (1, 3), (1, 11), (1, 16), (1, 17), (2, 6), (2, 8), (2, 13), (3, 21), (3, 22), (3, 23), (4, 6), (4, 21), (4, 23), (5, 6), (5, 10), (5, 21), (6, 9), (6, 19), (7, 15), (7, 17), (7, 24), (7, 25), (8, 9), (8, 12), (8, 14), (9, 10), (10, 14), (10, 26), (11, 12), (11, 14), (11, 22), (12, 13), (12, 18), (13, 19), (14, 20), (15, 16), (15, 24), (16, 25), (17, 24), (17, 25), (18, 20), (18, 22), (19, 23), (20, 24), (20, 26), (21, 26), (22, 26)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  rintro ⟨col, hcol⟩
  have h2517 : col 25 ≠ col 17 := fun h => hcol (17, 25) (by simp [hE]) h.symm
  have hg : ∀ e ∈ E, (fun n => (col n - col 25) * (col 17 - col 25)) e.1 ≠ (fun n => (col n - col 25) * (col 17 - col 25)) e.2 :=
    fun e he => PEqualNP.Outside.L_lib_27306.L_lib_27306_perm _ _ _ _ h2517 (hcol e he)
  have h25 : (fun n => (col n - col 25) * (col 17 - col 25)) 25 = 0 := PEqualNP.Outside.L_lib_27306.L_lib_27306_p0 _ _
  have h17 : (fun n => (col n - col 25) * (col 17 - col 25)) 17 = 1 := PEqualNP.Outside.L_lib_27306.L_lib_27306_p1 _ _ h2517
  clear hcol
  generalize (fun n => (col n - col 25) * (col 17 - col 25)) = g at hg h25 h17
  subst hE
  exact PEqualNP.Outside.L_lib_27306.L_lib_27306_aux
      (g 25) h25 (g 17) h17 (hg (17, 25) (by simp)) (g 7) (hg (7, 17) (by simp))
      (hg (7, 25) (by simp)) (g 24) (hg (7, 24) (by simp)) (hg (17, 24) (by simp))
      (g 15) (hg (7, 15) (by simp)) (hg (15, 24) (by simp)) (g 16)
      (hg (15, 16) (by simp)) (hg (16, 25) (by simp)) (g 1) (hg (1, 16) (by simp))
      (hg (1, 17) (by simp)) (g 20) (hg (20, 24) (by simp)) (g 3) (hg (1, 3) (by simp))
      (g 11) (hg (1, 11) (by simp)) (g 22) (hg (3, 22) (by simp))
      (hg (11, 22) (by simp)) (g 26) (hg (20, 26) (by simp)) (hg (22, 26) (by simp))
      (g 18) (hg (18, 20) (by simp)) (hg (18, 22) (by simp)) (g 12)
      (hg (11, 12) (by simp)) (hg (12, 18) (by simp)) (g 0) (hg (0, 1) (by simp))
      (hg (0, 18) (by simp)) (g 14) (hg (11, 14) (by simp)) (hg (14, 20) (by simp))
      (g 23) (hg (0, 23) (by simp)) (hg (3, 23) (by simp)) (g 21)
      (hg (3, 21) (by simp)) (hg (21, 26) (by simp)) (g 13) (hg (0, 13) (by simp))
      (hg (12, 13) (by simp)) (g 10) (hg (10, 14) (by simp)) (hg (10, 26) (by simp))
      (g 8) (hg (8, 12) (by simp)) (hg (8, 14) (by simp)) (g 9) (hg (8, 9) (by simp))
      (hg (9, 10) (by simp)) (g 4) (hg (4, 21) (by simp)) (hg (4, 23) (by simp)) (g 6)
      (hg (4, 6) (by simp)) (hg (6, 9) (by simp)) (g 19) (hg (6, 19) (by simp))
      (hg (13, 19) (by simp)) (hg (19, 23) (by simp)) (g 2) (hg (2, 6) (by simp))
      (hg (2, 8) (by simp)) (hg (2, 13) (by simp)) (g 5) (hg (5, 6) (by simp))
      (hg (5, 10) (by simp)) (hg (5, 21) (by simp))
