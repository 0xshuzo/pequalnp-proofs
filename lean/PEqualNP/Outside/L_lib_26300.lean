import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import PEqualNP.Defs

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_26300 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 3), (0, 9), (1, 2), (1, 5), (1, 8), (1, 9), (2, 8), (2, 9), (3, 4), (3, 7), (3, 8), (4, 5), (4, 7), (5, 6), (6, 7), (6, 9), (7, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  generalize col 0 = a0 at *
  generalize col 1 = a1 at *
  generalize col 2 = a2 at *
  generalize col 3 = a3 at *
  generalize col 4 = a4 at *
  generalize col 5 = a5 at *
  generalize col 6 = a6 at *
  generalize col 7 = a7 at *
  generalize col 8 = a8 at *
  generalize col 9 = a9 at *
  fin_cases a2 <;> fin_cases a9 <;> try simp_all
  all_goals (fin_cases a1 <;> try simp_all)
  all_goals (fin_cases a8 <;> try simp_all)
  all_goals (fin_cases a0 <;> try simp_all)
  all_goals (fin_cases a3 <;> try simp_all)
  all_goals (fin_cases a7 <;> try simp_all)
  all_goals (fin_cases a6 <;> try simp_all)
  all_goals (fin_cases a4 <;> try simp_all)
  all_goals (fin_cases a5 <;> try simp_all)
