import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_26381 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 6), (0, 9), (1, 3), (1, 5), (1, 9), (2, 3), (2, 4), (2, 5), (3, 4), (3, 6), (4, 8), (4, 9), (5, 7), (5, 8), (6, 7), (6, 8), (7, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Fin 3,
      ¬ (a0 ≠ a2 ∧ a0 ≠ a6 ∧ a0 ≠ a9 ∧ a1 ≠ a3 ∧ a1 ≠ a5 ∧ a1 ≠ a9 ∧ a2 ≠ a3 ∧ a2 ≠ a4 ∧
        a2 ≠ a5 ∧ a3 ≠ a4 ∧ a3 ≠ a6 ∧ a4 ≠ a8 ∧ a4 ≠ a9 ∧ a5 ≠ a7 ∧ a5 ≠ a8 ∧ a6 ≠ a7 ∧
        a6 ≠ a8 ∧ a7 ≠ a9) := by
    decide +kernel
  simp only [List.mem_cons, forall_eq_or_imp, forall_eq, List.not_mem_nil, or_false, forall_const] at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18⟩ := h
  exact key _ _ _ _ _ _ _ _ _ _ ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18⟩
