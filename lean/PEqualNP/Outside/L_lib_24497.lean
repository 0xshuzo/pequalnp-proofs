import PEqualNP.Defs
import Mathlib

theorem PEqualNP.Outside.L_lib_24497 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∃ c : Fin n × Fin 3 → Fin 3, ∀ p q : Fin n × Fin 3,
      ((p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (adj p.1 q.1 = true ∧ p.2 = q.2)) → c p ≠ c q) ↔
  (∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) := by
  intro n adj
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun v => c (v, 0), fun u v huv => hc (u, 0) (v, 0) (Or.inr ⟨huv, rfl⟩)⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun p => c p.1 + p.2, ?_⟩
    rintro ⟨u, i⟩ ⟨v, j⟩ (⟨huv, hij⟩ | ⟨huv, hij⟩)
    · change u = v at huv
      change i ≠ j at hij
      subst v
      exact fun eq => hij (add_left_cancel eq)
    · change i = j at hij
      subst j
      exact fun eq => hc u v huv (add_right_cancel eq)
