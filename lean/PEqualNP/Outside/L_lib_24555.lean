import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24555 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
  ∃ o : Fin n → Fin n → Bool,
    (∀ u v, adj u v = true → o u v ≠ o v u) ∧
    ∀ w x y z : Fin n, adj w x = true → adj x y = true → adj y z = true →
      ¬ (o w x = true ∧ o x y = true ∧ o y z = true) := by
  intro n adj ⟨c, hc⟩
  refine ⟨fun u v => decide (c u < c v), ?_, ?_⟩
  · intro u v huv
    have hne := hc u v huv
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h, not_lt.mpr h.le]
    · simp [h, not_lt.mpr h.le]
  · intro w x y z _ _ _ ⟨h1, h2, h3⟩
    simp only [decide_eq_true_eq] at h1 h2 h3
    have a := (c w).isLt
    have b := (c z).isLt
    have e1 : (c w).val < (c x).val := h1
    have e2 : (c x).val < (c y).val := h2
    have e3 : (c y).val < (c z).val := h3
    omega
