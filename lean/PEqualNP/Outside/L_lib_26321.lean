import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26321

lemma key : ∀ c1 c2 : Fin 3, c1 ≠ c2 → ∀ c3 : Fin 3, c1 ≠ c3 → c2 ≠ c3 →
    ∀ c5 : Fin 3, c1 ≠ c5 → c2 ≠ c5 → ∀ c6 : Fin 3, c2 ≠ c6 → c3 ≠ c6 →
    ∀ c9 : Fin 3, c1 ≠ c9 → c3 ≠ c9 → ∀ c8 : Fin 3, c1 ≠ c8 → c8 ≠ c9 →
    ∀ c0 : Fin 3, c0 ≠ c2 → c0 ≠ c8 → ∀ c7 : Fin 3, c0 ≠ c7 → c5 ≠ c7 →
    ∀ c4 : Fin 3, c4 ≠ c6 → c4 ≠ c7 → c4 ≠ c8 → False := by
  decide +kernel

end PEqualNP.Outside.L_lib_26321

theorem PEqualNP.Outside.L_lib_26321 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 7), (0, 8), (1, 2), (1, 3), (1, 5), (1, 8), (1, 9), (2, 3), (2, 5), (2, 6), (3, 6), (3, 9), (4, 6), (4, 7), (4, 8), (5, 7), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have h02 := h (0, 2) (by simp)
  have h07 := h (0, 7) (by simp)
  have h08 := h (0, 8) (by simp)
  have h12 := h (1, 2) (by simp)
  have h13 := h (1, 3) (by simp)
  have h15 := h (1, 5) (by simp)
  have h18 := h (1, 8) (by simp)
  have h19 := h (1, 9) (by simp)
  have h23 := h (2, 3) (by simp)
  have h25 := h (2, 5) (by simp)
  have h26 := h (2, 6) (by simp)
  have h36 := h (3, 6) (by simp)
  have h39 := h (3, 9) (by simp)
  have h46 := h (4, 6) (by simp)
  have h47 := h (4, 7) (by simp)
  have h48 := h (4, 8) (by simp)
  have h57 := h (5, 7) (by simp)
  have h89 := h (8, 9) (by simp)
  exact PEqualNP.Outside.L_lib_26321.key _ _ h12 _ h13 h23 _ h15 h25 _ h26 h36 _ h19 h39 _ h18 h89
    _ h02 h08 _ h07 h57 _ h46 h47 h48
