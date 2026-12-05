import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24739 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a : Fin n),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (∀ u v, u ≠ a → v ≠ a → adj a u = false → adj a v = false → adj u v = false) →
  ((∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) ↔
   ∃ b : Fin n → Bool, ∀ u v, adj a u = true → adj a v = true → adj u v = true → b u ≠ b v) := by
  intro n adj a hsym hloop hind
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun u => decide (c u = c a + 1), ?_⟩
    intro u v hu hv huv
    have h1 : c a ≠ c u := hc a u hu
    have h2 : c a ≠ c v := hc a v hv
    have h3 : c u ≠ c v := hc u v huv
    simp only [ne_eq, decide_eq_decide]
    generalize c u = x at *
    generalize c v = y at *
    generalize c a = z at *
    revert x y z
    decide
  · rintro ⟨b, hb⟩
    refine ⟨fun u => if adj a u = true then (if b u = true then 1 else 2) else 0, ?_⟩
    intro u v huv
    by_cases hu : adj a u = true <;> by_cases hv : adj a v = true
    · have := hb u v hu hv huv
      cases hbu : b u <;> cases hbv : b v <;> simp_all
    · simp only [Bool.not_eq_true] at hv
      simp only [hu, hv]
      cases b u <;> cases b v <;> decide
    · simp only [Bool.not_eq_true] at hu
      simp only [hu, hv]
      cases b u <;> cases b v <;> decide
    · exfalso
      simp only [Bool.not_eq_true] at hu hv
      by_cases hua : u = a
      · subst hua; rw [hv] at huv; exact Bool.false_ne_true huv
      by_cases hva : v = a
      · subst hva; rw [hsym, hu] at huv; exact Bool.false_ne_true huv
      rw [hind u v hua hva hu hv] at huv
      exact Bool.false_ne_true huv
