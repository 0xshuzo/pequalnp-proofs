import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26245

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
lemma key : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Fin 3,
    a0 ≠ a2 → a0 ≠ a3 → a0 ≠ a6 → a0 ≠ a7 → a1 ≠ a2 → a1 ≠ a4 → a1 ≠ a5 → a1 ≠ a8 →
    a2 ≠ a3 → a2 ≠ a5 → a2 ≠ a8 → a3 ≠ a4 → a3 ≠ a7 → a3 ≠ a9 → a4 ≠ a6 → a5 ≠ a6 →
    a7 ≠ a9 → a8 ≠ a9 → False := by
  decide +kernel

end PEqualNP.Outside.L_lib_26245

theorem PEqualNP.Outside.L_lib_26245 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 3), (0, 6), (0, 7), (1, 2), (1, 4), (1, 5), (1, 8), (2, 3), (2, 5), (2, 8), (3, 4), (3, 7), (3, 9), (4, 6), (5, 6), (7, 9), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  rintro E rfl ⟨col, h⟩
  have := fun e he => h e he
  simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, or_false, forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  exact PEqualNP.Outside.L_lib_26245.key _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
