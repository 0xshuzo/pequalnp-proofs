import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26372_aux

set_option maxRecDepth 100000 in
theorem core :
    ∀ a2 : Fin 3,
    ∀ a9 : Fin 3,
    a2 ≠ a9 →
    ∀ a0 : Fin 3,
    a0 ≠ a2 →
    a0 ≠ a9 →
    ∀ a1 : Fin 3,
    a1 ≠ a2 →
    a1 ≠ a9 →
    ∀ a3 : Fin 3,
    a0 ≠ a3 →
    a2 ≠ a3 →
    ∀ a4 : Fin 3,
    a1 ≠ a4 →
    a2 ≠ a4 →
    ∀ a7 : Fin 3,
    a1 ≠ a7 →
    a7 ≠ a9 →
    ∀ a5 : Fin 3,
    a3 ≠ a5 →
    a5 ≠ a7 →
    ∀ a6 : Fin 3,
    a4 ≠ a6 →
    a5 ≠ a6 →
    ∀ a8 : Fin 3,
    a0 ≠ a8 →
    a6 ≠ a8 →
    a8 ≠ a9 →
    False := by
  decide +kernel

end PEqualNP.Outside.L_lib_26372_aux

theorem PEqualNP.Outside.L_lib_26372 :
    ∀ (E : List (ℕ × ℕ)), E = [(0, 2), (0, 3), (0, 8), (0, 9), (1, 2), (1, 4), (1, 7), (1, 9), (2, 3), (2, 4), (2, 9), (3, 5), (4, 6), (5, 6), (5, 7), (6, 8), (7, 9), (8, 9)] → ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  exact PEqualNP.Outside.L_lib_26372_aux.core (col 2) (col 9) h10 (col 0) h0 h3 (col 1) h4 h7 (col 3) h1 h8 (col 4) h5 h9 (col 7) h6 h16 (col 5) h11 h14 (col 6) h12 h13 (col 8) h2 h15 h17
