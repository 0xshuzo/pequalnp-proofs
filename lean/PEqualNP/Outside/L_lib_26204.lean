import Mathlib
import PEqualNP.Defs


theorem PEqualNP.Outside.L_lib_26204 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (2, 4), (2, 5), (3, 5)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, h⟩
  subst hE
  have h1 := h (0,1) (by simp)
  have h2 := h (0,2) (by simp)
  have h3 := h (0,3) (by simp)
  have h4 := h (0,4) (by simp)
  have h5 := h (0,5) (by simp)
  have h6 := h (1,3) (by simp)
  have h7 := h (1,4) (by simp)
  have h8 := h (2,4) (by simp)
  have h9 := h (2,5) (by simp)
  have h10 := h (3,5) (by simp)
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  clear h
  generalize col 0 = a at *
  generalize col 1 = b at *
  generalize col 2 = c at *
  generalize col 3 = d at *
  generalize col 4 = e at *
  generalize col 5 = f at *
  revert a b c d e f
  decide
