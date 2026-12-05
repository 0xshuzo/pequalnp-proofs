import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24466 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a : Fin n),
    adj a a = false → (∀ v, v ≠ a → adj a v = true) →
    ((∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) ↔
    (∃ b : Fin n → Bool, ∀ u v, u ≠ a → v ≠ a → adj u v = true → b u ≠ b v)) := by
  intro n adj a hloop hall
  have key : ∀ x y z : Fin 3, x ≠ z → y ≠ z → x ≠ y →
      decide (x = z + 1) ≠ decide (y = z + 1) := by decide
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun u => decide (c u = c a + 1), ?_⟩
    intro u v hu hv huv
    exact key (c u) (c v) (c a) (fun h => hc a u (hall u hu) h.symm)
      (fun h => hc a v (hall v hv) h.symm) (hc u v huv)
  · rintro ⟨b, hb⟩
    refine ⟨fun u => if u = a then 2 else if b u then 0 else 1, ?_⟩
    intro u v huv
    by_cases hu : u = a <;> by_cases hv : v = a
    · subst hu; subst hv; simp [hloop] at huv
    · simp only [hu, hv, ite_true, ite_false]
      cases b v <;> decide
    · simp only [hu, hv, ite_true, ite_false]
      cases b u <;> decide
    · have h := hb u v hu hv huv
      simp only [hu, hv, ite_false]
      cases hbu : b u <;> cases hbv : b v <;> simp_all
