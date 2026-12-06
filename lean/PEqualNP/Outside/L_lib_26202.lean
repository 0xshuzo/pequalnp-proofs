import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26202 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 5), (2, 4), (2, 6), (3, 5), (4, 6), (5, 6)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE h
  subst hE
  obtain ⟨col, hc⟩ := h

  have key : ∀ c : Fin 7 → Fin 3, ¬ (c 0 ≠ c 1 ∧ c 0 ≠ c 2 ∧ c 0 ≠ c 3 ∧ c 0 ≠ c 4 ∧ c 1 ≠ c 3 ∧
      c 1 ≠ c 5 ∧ c 2 ≠ c 4 ∧ c 2 ≠ c 6 ∧ c 3 ≠ c 5 ∧ c 4 ≠ c 6 ∧ c 5 ≠ c 6) := by
    decide +kernel
  exact key (fun i => col i.val) ⟨hc (0, 1) (by simp), hc (0, 2) (by simp), hc (0, 3) (by simp),
    hc (0, 4) (by simp), hc (1, 3) (by simp), hc (1, 5) (by simp), hc (2, 4) (by simp),
    hc (2, 6) (by simp), hc (3, 5) (by simp), hc (4, 6) (by simp), hc (5, 6) (by simp)⟩
