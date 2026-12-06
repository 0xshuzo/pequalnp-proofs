import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26265

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
lemma key : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Fin 3,
    a0 ≠ a1 → a0 ≠ a5 → a0 ≠ a8 → a1 ≠ a2 → a1 ≠ a4 → a2 ≠ a6 → a2 ≠ a7 → a2 ≠ a9 →
    a3 ≠ a4 → a3 ≠ a6 → a3 ≠ a7 → a3 ≠ a8 → a4 ≠ a9 → a5 ≠ a7 → a5 ≠ a9 → a6 ≠ a7 →
    a7 ≠ a9 → a8 ≠ a9 → False := by
  decide +revert

end PEqualNP.Outside.L_lib_26265

open PEqualNP.Outside.L_lib_26265 in
set_option maxRecDepth 100000 in

theorem PEqualNP.Outside.L_lib_26265 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 5), (0, 8), (1, 2), (1, 4), (2, 6), (2, 7), (2, 9), (3, 4), (3, 6), (3, 7), (3, 8), (4, 9), (5, 7), (5, 9), (6, 7), (7, 9), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, h⟩
  subst hE
  simp only [List.mem_cons, forall_eq_or_imp, forall_eq, List.not_mem_nil, or_false] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  exact key _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
