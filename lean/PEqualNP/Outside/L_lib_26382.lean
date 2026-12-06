import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26382

lemma key : ∀ a0 a3 : Fin 3, a0 ≠ a3 → ∀ a6 : Fin 3, a0 ≠ a6 → a3 ≠ a6 →
    ∀ a5 : Fin 3, a3 ≠ a5 → ∀ a7 : Fin 3, a3 ≠ a7 → a5 ≠ a7 →
    ∀ a8 : Fin 3, a5 ≠ a8 → a6 ≠ a8 →
    ∀ a4 : Fin 3, a4 ≠ a6 → a4 ≠ a7 → a4 ≠ a8 →
    ∀ a1 : Fin 3, a1 ≠ a4 → a1 ≠ a7 →
    ∀ a9 : Fin 3, a0 ≠ a9 → a1 ≠ a9 →
    ∀ a2 : Fin 3, a2 ≠ a5 → a2 ≠ a8 → a2 ≠ a9 → False := by
  decide +kernel

end PEqualNP.Outside.L_lib_26382

open PEqualNP.Outside.L_lib_26382 in

theorem PEqualNP.Outside.L_lib_26382 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 6), (0, 9), (1, 4), (1, 7), (1, 9), (2, 5), (2, 8), (2, 9), (3, 5), (3, 6), (3, 7), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  rintro ⟨col, h⟩
  subst hE
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  exact key _ _ h1 _ h2 h11 _ h10 _ h12 h16 _ h17 h18 _ h13 h14 h15 _ h4 h5 _ h3 h6 _ h7 h8 h9
