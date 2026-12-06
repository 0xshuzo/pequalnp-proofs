import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26286

theorem noCol : ∀ c2 : Fin 3, ∀ c3 : Fin 3, c2 ≠ c3 → ∀ c8 : Fin 3, c2 ≠ c8 → c3 ≠ c8 → ∀ c4 : Fin 3, c2 ≠ c4 → ∀ c6 : Fin 3, c3 ≠ c6 → c4 ≠ c6 → ∀ c9 : Fin 3, c8 ≠ c9 → c6 ≠ c9 → ∀ c7 : Fin 3, c2 ≠ c7 → c7 ≠ c9 → ∀ c5 : Fin 3, c3 ≠ c5 → c5 ≠ c7 → ∀ c0 : Fin 3, c0 ≠ c4 → c0 ≠ c5 → ∀ c1 : Fin 3, c1 ≠ c4 → c1 ≠ c5 → c0 ≠ c1 → False := by
  intro c2
  fin_cases c2
  all_goals intro c3
  all_goals fin_cases c3
  all_goals intro h2_3
  all_goals try (first | exact absurd rfl h2_3)
  all_goals intro c8
  all_goals fin_cases c8
  all_goals intro h2_8 h3_8
  all_goals try (first | exact absurd rfl h2_8 | exact absurd rfl h3_8)
  all_goals intro c4
  all_goals fin_cases c4
  all_goals intro h2_4
  all_goals try (first | exact absurd rfl h2_4)
  all_goals intro c6
  all_goals fin_cases c6
  all_goals intro h3_6 h4_6
  all_goals try (first | exact absurd rfl h3_6 | exact absurd rfl h4_6)
  all_goals intro c9
  all_goals fin_cases c9
  all_goals intro h8_9 h6_9
  all_goals try (first | exact absurd rfl h8_9 | exact absurd rfl h6_9)
  all_goals intro c7
  all_goals fin_cases c7
  all_goals intro h2_7 h7_9
  all_goals try (first | exact absurd rfl h2_7 | exact absurd rfl h7_9)
  all_goals intro c5
  all_goals fin_cases c5
  all_goals intro h3_5 h5_7
  all_goals try (first | exact absurd rfl h3_5 | exact absurd rfl h5_7)
  all_goals intro c0
  all_goals fin_cases c0
  all_goals intro h0_4 h0_5
  all_goals try (first | exact absurd rfl h0_4 | exact absurd rfl h0_5)
  all_goals intro c1
  all_goals fin_cases c1
  all_goals intro h1_4 h1_5 h0_1
  all_goals try (first | exact absurd rfl h1_4 | exact absurd rfl h1_5 | exact absurd rfl h0_1)

end PEqualNP.Outside.L_lib_26286

theorem PEqualNP.Outside.L_lib_26286 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (2, 4), (2, 7), (2, 8), (3, 5), (3, 6), (3, 8), (4, 6), (5, 7), (6, 9), (7, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨col, h⟩
  exact PEqualNP.Outside.L_lib_26286.noCol (col 2) (col 3) (h (2, 3) (by simp)) (col 8) (h (2, 8) (by simp)) (h (3, 8) (by simp)) (col 4) (h (2, 4) (by simp)) (col 6) (h (3, 6) (by simp)) (h (4, 6) (by simp)) (col 9) (h (8, 9) (by simp)) (h (6, 9) (by simp)) (col 7) (h (2, 7) (by simp)) (h (7, 9) (by simp)) (col 5) (h (3, 5) (by simp)) (h (5, 7) (by simp)) (col 0) (h (0, 4) (by simp)) (h (0, 5) (by simp)) (col 1) (h (1, 4) (by simp)) (h (1, 5) (by simp)) (h (0, 1) (by simp))
