import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26216_aux

theorem fin3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

end PEqualNP.Outside.L_lib_26216_aux

open PEqualNP.Outside.L_lib_26216_aux in
theorem PEqualNP.Outside.L_lib_26216 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 6), (1, 7), (1, 8), (2, 6), (3, 7), (4, 5), (4, 8), (5, 8), (6, 7)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have e0_2 : col 0 ≠ col 2 := h (0, 2) (by simp)
  have e0_3 : col 0 ≠ col 3 := h (0, 3) (by simp)
  have e0_4 : col 0 ≠ col 4 := h (0, 4) (by simp)
  have e0_5 : col 0 ≠ col 5 := h (0, 5) (by simp)
  have e1_2 : col 1 ≠ col 2 := h (1, 2) (by simp)
  have e1_3 : col 1 ≠ col 3 := h (1, 3) (by simp)
  have e1_6 : col 1 ≠ col 6 := h (1, 6) (by simp)
  have e1_7 : col 1 ≠ col 7 := h (1, 7) (by simp)
  have e1_8 : col 1 ≠ col 8 := h (1, 8) (by simp)
  have e2_6 : col 2 ≠ col 6 := h (2, 6) (by simp)
  have e3_7 : col 3 ≠ col 7 := h (3, 7) (by simp)
  have e4_5 : col 4 ≠ col 5 := h (4, 5) (by simp)
  have e4_8 : col 4 ≠ col 8 := h (4, 8) (by simp)
  have e5_8 : col 5 ≠ col 8 := h (5, 8) (by simp)
  have e6_7 : col 6 ≠ col 7 := h (6, 7) (by simp)
  generalize col 0 = a0 at *
  generalize col 1 = a1 at *
  generalize col 2 = a2 at *
  generalize col 3 = a3 at *
  generalize col 4 = a4 at *
  generalize col 5 = a5 at *
  generalize col 6 = a6 at *
  generalize col 7 = a7 at *
  generalize col 8 = a8 at *
  clear h
  rcases fin3 a1 with rfl | rfl | rfl
  · rcases fin3 a2 with rfl | rfl | rfl
    · exact e1_2 rfl
    · rcases fin3 a6 with rfl | rfl | rfl
      · exact e1_6 rfl
      · exact e2_6 rfl
      · rcases fin3 a7 with rfl | rfl | rfl
        · exact e1_7 rfl
        · rcases fin3 a3 with rfl | rfl | rfl
          · exact e1_3 rfl
          · exact e3_7 rfl
          · rcases fin3 a0 with rfl | rfl | rfl
            · rcases fin3 a4 with rfl | rfl | rfl
              · exact e0_4 rfl
              · rcases fin3 a5 with rfl | rfl | rfl
                · exact e0_5 rfl
                · exact e4_5 rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · exact e1_8 rfl
                  · exact e4_8 rfl
                  · exact e5_8 rfl
              · rcases fin3 a5 with rfl | rfl | rfl
                · exact e0_5 rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · exact e1_8 rfl
                  · exact e5_8 rfl
                  · exact e4_8 rfl
                · exact e4_5 rfl
            · exact e0_2 rfl
            · exact e0_3 rfl
        · exact e6_7 rfl
    · rcases fin3 a6 with rfl | rfl | rfl
      · exact e1_6 rfl
      · rcases fin3 a7 with rfl | rfl | rfl
        · exact e1_7 rfl
        · exact e6_7 rfl
        · rcases fin3 a3 with rfl | rfl | rfl
          · exact e1_3 rfl
          · rcases fin3 a0 with rfl | rfl | rfl
            · rcases fin3 a4 with rfl | rfl | rfl
              · exact e0_4 rfl
              · rcases fin3 a5 with rfl | rfl | rfl
                · exact e0_5 rfl
                · exact e4_5 rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · exact e1_8 rfl
                  · exact e4_8 rfl
                  · exact e5_8 rfl
              · rcases fin3 a5 with rfl | rfl | rfl
                · exact e0_5 rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · exact e1_8 rfl
                  · exact e5_8 rfl
                  · exact e4_8 rfl
                · exact e4_5 rfl
            · exact e0_3 rfl
            · exact e0_2 rfl
          · exact e3_7 rfl
      · exact e2_6 rfl
  · rcases fin3 a2 with rfl | rfl | rfl
    · rcases fin3 a6 with rfl | rfl | rfl
      · exact e2_6 rfl
      · exact e1_6 rfl
      · rcases fin3 a7 with rfl | rfl | rfl
        · rcases fin3 a3 with rfl | rfl | rfl
          · exact e3_7 rfl
          · exact e1_3 rfl
          · rcases fin3 a0 with rfl | rfl | rfl
            · exact e0_2 rfl
            · rcases fin3 a4 with rfl | rfl | rfl
              · rcases fin3 a5 with rfl | rfl | rfl
                · exact e4_5 rfl
                · exact e0_5 rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · exact e4_8 rfl
                  · exact e1_8 rfl
                  · exact e5_8 rfl
              · exact e0_4 rfl
              · rcases fin3 a5 with rfl | rfl | rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · exact e5_8 rfl
                  · exact e1_8 rfl
                  · exact e4_8 rfl
                · exact e0_5 rfl
                · exact e4_5 rfl
            · exact e0_3 rfl
        · exact e1_7 rfl
        · exact e6_7 rfl
    · exact e1_2 rfl
    · rcases fin3 a6 with rfl | rfl | rfl
      · rcases fin3 a7 with rfl | rfl | rfl
        · exact e6_7 rfl
        · exact e1_7 rfl
        · rcases fin3 a3 with rfl | rfl | rfl
          · rcases fin3 a0 with rfl | rfl | rfl
            · exact e0_3 rfl
            · rcases fin3 a4 with rfl | rfl | rfl
              · rcases fin3 a5 with rfl | rfl | rfl
                · exact e4_5 rfl
                · exact e0_5 rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · exact e4_8 rfl
                  · exact e1_8 rfl
                  · exact e5_8 rfl
              · exact e0_4 rfl
              · rcases fin3 a5 with rfl | rfl | rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · exact e5_8 rfl
                  · exact e1_8 rfl
                  · exact e4_8 rfl
                · exact e0_5 rfl
                · exact e4_5 rfl
            · exact e0_2 rfl
          · exact e1_3 rfl
          · exact e3_7 rfl
      · exact e1_6 rfl
      · exact e2_6 rfl
  · rcases fin3 a2 with rfl | rfl | rfl
    · rcases fin3 a6 with rfl | rfl | rfl
      · exact e2_6 rfl
      · rcases fin3 a7 with rfl | rfl | rfl
        · rcases fin3 a3 with rfl | rfl | rfl
          · exact e3_7 rfl
          · rcases fin3 a0 with rfl | rfl | rfl
            · exact e0_2 rfl
            · exact e0_3 rfl
            · rcases fin3 a4 with rfl | rfl | rfl
              · rcases fin3 a5 with rfl | rfl | rfl
                · exact e4_5 rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · exact e4_8 rfl
                  · exact e5_8 rfl
                  · exact e1_8 rfl
                · exact e0_5 rfl
              · rcases fin3 a5 with rfl | rfl | rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · exact e5_8 rfl
                  · exact e4_8 rfl
                  · exact e1_8 rfl
                · exact e4_5 rfl
                · exact e0_5 rfl
              · exact e0_4 rfl
          · exact e1_3 rfl
        · exact e6_7 rfl
        · exact e1_7 rfl
      · exact e1_6 rfl
    · rcases fin3 a6 with rfl | rfl | rfl
      · rcases fin3 a7 with rfl | rfl | rfl
        · exact e6_7 rfl
        · rcases fin3 a3 with rfl | rfl | rfl
          · rcases fin3 a0 with rfl | rfl | rfl
            · exact e0_3 rfl
            · exact e0_2 rfl
            · rcases fin3 a4 with rfl | rfl | rfl
              · rcases fin3 a5 with rfl | rfl | rfl
                · exact e4_5 rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · exact e4_8 rfl
                  · exact e5_8 rfl
                  · exact e1_8 rfl
                · exact e0_5 rfl
              · rcases fin3 a5 with rfl | rfl | rfl
                · rcases fin3 a8 with rfl | rfl | rfl
                  · exact e5_8 rfl
                  · exact e4_8 rfl
                  · exact e1_8 rfl
                · exact e4_5 rfl
                · exact e0_5 rfl
              · exact e0_4 rfl
          · exact e3_7 rfl
          · exact e1_3 rfl
        · exact e1_7 rfl
      · exact e2_6 rfl
      · exact e1_6 rfl
    · exact e1_2 rfl
