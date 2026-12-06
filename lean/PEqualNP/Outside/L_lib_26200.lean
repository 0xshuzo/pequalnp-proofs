import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26200

theorem noCol : ∀ c0 : Fin 3, ∀ c1 : Fin 3, c0 ≠ c1 → ∀ c4 : Fin 3, c0 ≠ c4 → c1 ≠ c4 → ∀ c3 : Fin 3, c3 ≠ c4 → ∀ c10 : Fin 3, c1 ≠ c10 → c3 ≠ c10 → ∀ c7 : Fin 3, c0 ≠ c7 → c7 ≠ c10 → ∀ c9 : Fin 3, c4 ≠ c9 → c7 ≠ c9 → ∀ c11 : Fin 3, c0 ≠ c11 → c3 ≠ c11 → ∀ c5 : Fin 3, c1 ≠ c5 → c5 ≠ c9 → c5 ≠ c11 → ∀ c2 : Fin 3, c2 ≠ c9 → c2 ≠ c11 → ∀ c6 : Fin 3, c0 ≠ c6 → c6 ≠ c10 → c2 ≠ c6 → ∀ c8 : Fin 3, c3 ≠ c8 → c7 ≠ c8 → c2 ≠ c8 → False := by
  intro c0
  fin_cases c0
  all_goals intro c1
  all_goals fin_cases c1
  all_goals intro h0_1
  all_goals try (first | exact absurd rfl h0_1)
  all_goals intro c4
  all_goals fin_cases c4
  all_goals intro h0_4 h1_4
  all_goals try (first | exact absurd rfl h0_4 | exact absurd rfl h1_4)
  all_goals intro c3
  all_goals fin_cases c3
  all_goals intro h3_4
  all_goals try (first | exact absurd rfl h3_4)
  all_goals intro c10
  all_goals fin_cases c10
  all_goals intro h1_10 h3_10
  all_goals try (first | exact absurd rfl h1_10 | exact absurd rfl h3_10)
  all_goals intro c7
  all_goals fin_cases c7
  all_goals intro h0_7 h7_10
  all_goals try (first | exact absurd rfl h0_7 | exact absurd rfl h7_10)
  all_goals intro c9
  all_goals fin_cases c9
  all_goals intro h4_9 h7_9
  all_goals try (first | exact absurd rfl h4_9 | exact absurd rfl h7_9)
  all_goals intro c11
  all_goals fin_cases c11
  all_goals intro h0_11 h3_11
  all_goals try (first | exact absurd rfl h0_11 | exact absurd rfl h3_11)
  all_goals intro c5
  all_goals fin_cases c5
  all_goals intro h1_5 h5_9 h5_11
  all_goals try (first | exact absurd rfl h1_5 | exact absurd rfl h5_9 | exact absurd rfl h5_11)
  all_goals intro c2
  all_goals fin_cases c2
  all_goals intro h2_9 h2_11
  all_goals try (first | exact absurd rfl h2_9 | exact absurd rfl h2_11)
  all_goals intro c6
  all_goals fin_cases c6
  all_goals intro h0_6 h6_10 h2_6
  all_goals try (first | exact absurd rfl h0_6 | exact absurd rfl h6_10)
  all_goals intro c8
  all_goals fin_cases c8
  all_goals intro h3_8 h7_8 h2_8
  all_goals (first | exact absurd rfl h3_8 | exact absurd rfl h7_8 | exact absurd rfl h2_8)

end PEqualNP.Outside.L_lib_26200

theorem PEqualNP.Outside.L_lib_26200 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 4), (0, 6), (0, 7), (0, 11), (1, 4), (1, 5), (1, 10), (2, 6), (2, 8), (2, 9), (2, 11), (3, 4), (3, 8), (3, 10), (3, 11), (4, 9), (5, 9), (5, 11), (6, 10), (7, 8), (7, 9), (7, 10)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨col, h⟩
  exact PEqualNP.Outside.L_lib_26200.noCol (col 0) (col 1) (h (0, 1) (by simp)) (col 4) (h (0, 4) (by simp)) (h (1, 4) (by simp)) (col 3) (h (3, 4) (by simp)) (col 10) (h (1, 10) (by simp)) (h (3, 10) (by simp)) (col 7) (h (0, 7) (by simp)) (h (7, 10) (by simp)) (col 9) (h (4, 9) (by simp)) (h (7, 9) (by simp)) (col 11) (h (0, 11) (by simp)) (h (3, 11) (by simp)) (col 5) (h (1, 5) (by simp)) (h (5, 9) (by simp)) (h (5, 11) (by simp)) (col 2) (h (2, 9) (by simp)) (h (2, 11) (by simp)) (col 6) (h (0, 6) (by simp)) (h (6, 10) (by simp)) (h (2, 6) (by simp)) (col 8) (h (3, 8) (by simp)) (h (7, 8) (by simp)) (h (2, 8) (by simp))
