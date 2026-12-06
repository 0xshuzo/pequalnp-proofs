import Mathlib
import PEqualNP.Defs


theorem PEqualNP.Outside.L_lib_26227 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 4), (0, 6), (1, 3), (1, 5), (1, 6), (2, 3), (2, 6), (2, 8), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 8), (7, 8)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, or_false, forall_eq, ne_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  have l0 := (col 0).isLt
  have l1 := (col 1).isLt
  have l2 := (col 2).isLt
  have l3 := (col 3).isLt
  have l4 := (col 4).isLt
  have l5 := (col 5).isLt
  have l6 := (col 6).isLt
  have l7 := (col 7).isLt
  have l8 := (col 8).isLt
  simp only [Fin.ext_iff] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  omega
