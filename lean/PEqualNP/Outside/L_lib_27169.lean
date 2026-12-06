import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27169_aux

theorem F (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

set_option maxHeartbeats 4000000 in
theorem aux (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 : Fin 3)
    (h0 : a0 ≠ a4)
    (h1 : a0 ≠ a16)
    (h2 : a0 ≠ a17)
    (h3 : a1 ≠ a2)
    (h4 : a1 ≠ a11)
    (h5 : a1 ≠ a12)
    (h6 : a2 ≠ a5)
    (h7 : a2 ≠ a10)
    (h8 : a3 ≠ a7)
    (h9 : a3 ≠ a9)
    (h10 : a3 ≠ a16)
    (h11 : a3 ≠ a17)
    (h12 : a4 ≠ a7)
    (h13 : a4 ≠ a8)
    (h14 : a4 ≠ a17)
    (h15 : a5 ≠ a11)
    (h16 : a5 ≠ a14)
    (h17 : a5 ≠ a15)
    (h18 : a6 ≠ a8)
    (h19 : a6 ≠ a9)
    (h20 : a6 ≠ a13)
    (h21 : a6 ≠ a14)
    (h22 : a7 ≠ a8)
    (h23 : a7 ≠ a10)
    (h24 : a7 ≠ a11)
    (h25 : a7 ≠ a13)
    (h26 : a7 ≠ a15)
    (h27 : a7 ≠ a16)
    (h28 : a8 ≠ a17)
    (h29 : a9 ≠ a16)
    (h30 : a9 ≠ a17)
    (h31 : a10 ≠ a14)
    (h32 : a10 ≠ a15)
    (h33 : a11 ≠ a15)
    (h34 : a12 ≠ a13)
    (h35 : a12 ≠ a14)
    (h36 : a12 ≠ a17)
    (h37 : a13 ≠ a16) : False := by
  rcases F a7 with h | h | h <;> subst h
  · rcases F a16 with h | h | h <;> subst h
    · exact absurd rfl h27
    · rcases F a3 with h | h | h <;> subst h
      · exact absurd rfl h8
      · exact absurd rfl h10
      · rcases F a9 with h | h | h <;> subst h
        · rcases F a17 with h | h | h <;> subst h
          · exact absurd rfl h30
          · rcases F a4 with h | h | h <;> subst h
            · exact absurd rfl h12
            · exact absurd rfl h14
            · rcases F a8 with h | h | h <;> subst h
              · exact absurd rfl h22
              · exact absurd rfl h28
              · exact absurd rfl h13
          · exact absurd rfl h11
        · exact absurd rfl h29
        · exact absurd rfl h9
    · rcases F a3 with h | h | h <;> subst h
      · exact absurd rfl h8
      · rcases F a9 with h | h | h <;> subst h
        · rcases F a17 with h | h | h <;> subst h
          · exact absurd rfl h30
          · exact absurd rfl h11
          · rcases F a4 with h | h | h <;> subst h
            · exact absurd rfl h12
            · rcases F a8 with h | h | h <;> subst h
              · exact absurd rfl h22
              · exact absurd rfl h13
              · exact absurd rfl h28
            · exact absurd rfl h14
        · exact absurd rfl h9
        · exact absurd rfl h29
      · exact absurd rfl h10
  · rcases F a16 with h | h | h <;> subst h
    · rcases F a3 with h | h | h <;> subst h
      · exact absurd rfl h10
      · exact absurd rfl h8
      · rcases F a9 with h | h | h <;> subst h
        · exact absurd rfl h29
        · rcases F a17 with h | h | h <;> subst h
          · rcases F a4 with h | h | h <;> subst h
            · exact absurd rfl h14
            · exact absurd rfl h12
            · rcases F a8 with h | h | h <;> subst h
              · exact absurd rfl h28
              · exact absurd rfl h22
              · exact absurd rfl h13
          · exact absurd rfl h30
          · exact absurd rfl h11
        · exact absurd rfl h9
    · exact absurd rfl h27
    · rcases F a3 with h | h | h <;> subst h
      · rcases F a9 with h | h | h <;> subst h
        · exact absurd rfl h9
        · rcases F a17 with h | h | h <;> subst h
          · exact absurd rfl h11
          · exact absurd rfl h30
          · rcases F a4 with h | h | h <;> subst h
            · rcases F a8 with h | h | h <;> subst h
              · exact absurd rfl h13
              · exact absurd rfl h22
              · exact absurd rfl h28
            · exact absurd rfl h12
            · exact absurd rfl h14
        · exact absurd rfl h29
      · exact absurd rfl h8
      · exact absurd rfl h10
  · rcases F a16 with h | h | h <;> subst h
    · rcases F a3 with h | h | h <;> subst h
      · exact absurd rfl h10
      · rcases F a9 with h | h | h <;> subst h
        · exact absurd rfl h29
        · exact absurd rfl h9
        · rcases F a17 with h | h | h <;> subst h
          · rcases F a4 with h | h | h <;> subst h
            · exact absurd rfl h14
            · rcases F a8 with h | h | h <;> subst h
              · exact absurd rfl h28
              · exact absurd rfl h13
              · exact absurd rfl h22
            · exact absurd rfl h12
          · exact absurd rfl h11
          · exact absurd rfl h30
      · exact absurd rfl h8
    · rcases F a3 with h | h | h <;> subst h
      · rcases F a9 with h | h | h <;> subst h
        · exact absurd rfl h9
        · exact absurd rfl h29
        · rcases F a17 with h | h | h <;> subst h
          · exact absurd rfl h11
          · rcases F a4 with h | h | h <;> subst h
            · rcases F a8 with h | h | h <;> subst h
              · exact absurd rfl h13
              · exact absurd rfl h28
              · exact absurd rfl h22
            · exact absurd rfl h14
            · exact absurd rfl h12
          · exact absurd rfl h30
      · exact absurd rfl h10
      · exact absurd rfl h8
    · exact absurd rfl h27

end PEqualNP.Outside.L_lib_27169_aux

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_27169 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 16), (0, 17), (1, 2), (1, 11), (1, 12), (2, 5), (2, 10), (3, 7), (3, 9), (3, 16), (3, 17), (4, 7), (4, 8), (4, 17), (5, 11), (5, 14), (5, 15), (6, 8), (6, 9), (6, 13), (6, 14), (7, 8), (7, 10), (7, 11), (7, 13), (7, 15), (7, 16), (8, 17), (9, 16), (9, 17), (10, 14), (10, 15), (11, 15), (12, 13), (12, 14), (12, 17), (13, 16)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  exact PEqualNP.Outside.L_lib_27169_aux.aux (col 0) (col 1) (col 2) (col 3) (col 4) (col 5) (col 6) (col 7) (col 8) (col 9) (col 10) (col 11) (col 12) (col 13) (col 14) (col 15) (col 16) (col 17) (h (0, 4) (by decide)) (h (0, 16) (by decide)) (h (0, 17) (by decide)) (h (1, 2) (by decide)) (h (1, 11) (by decide)) (h (1, 12) (by decide)) (h (2, 5) (by decide)) (h (2, 10) (by decide)) (h (3, 7) (by decide)) (h (3, 9) (by decide)) (h (3, 16) (by decide)) (h (3, 17) (by decide)) (h (4, 7) (by decide)) (h (4, 8) (by decide)) (h (4, 17) (by decide)) (h (5, 11) (by decide)) (h (5, 14) (by decide)) (h (5, 15) (by decide)) (h (6, 8) (by decide)) (h (6, 9) (by decide)) (h (6, 13) (by decide)) (h (6, 14) (by decide)) (h (7, 8) (by decide)) (h (7, 10) (by decide)) (h (7, 11) (by decide)) (h (7, 13) (by decide)) (h (7, 15) (by decide)) (h (7, 16) (by decide)) (h (8, 17) (by decide)) (h (9, 16) (by decide)) (h (9, 17) (by decide)) (h (10, 14) (by decide)) (h (10, 15) (by decide)) (h (11, 15) (by decide)) (h (12, 13) (by decide)) (h (12, 14) (by decide)) (h (12, 17) (by decide)) (h (13, 16) (by decide))
