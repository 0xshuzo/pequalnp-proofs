import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26228
set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
lemma key : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 : Fin 3,
    ¬ (x0 ≠ x2 ∧ x0 ≠ x4 ∧ x0 ≠ x5 ∧ x1 ≠ x3 ∧ x1 ≠ x4 ∧ x1 ≠ x5 ∧ x2 ≠ x6 ∧ x2 ≠ x8 ∧
    x3 ≠ x5 ∧ x3 ≠ x6 ∧ x3 ≠ x7 ∧ x4 ≠ x5 ∧ x5 ≠ x7 ∧ x5 ≠ x8 ∧ x6 ≠ x7 ∧ x7 ≠ x8) := by
  decide +kernel
end PEqualNP.Outside.L_lib_26228

open PEqualNP.Outside.L_lib_26228 in

theorem PEqualNP.Outside.L_lib_26228 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 6), (2, 8), (3, 5), (3, 6), (3, 7), (4, 5), (5, 7), (5, 8), (6, 7), (7, 8)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  rintro ⟨col, h⟩
  subst hE
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  exact key _ _ _ _ _ _ _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
