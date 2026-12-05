import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25032 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    ((∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) ↔
     ∃ S : Finset (Fin n), (∀ u v, u ∈ S → v ∈ S → adj u v = false) ∧
       ∃ b : Fin n → Bool, ∀ u v, u ∉ S → v ∉ S → adj u v = true → b u ≠ b v)
  ) := by
  intro n adj
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨Finset.univ.filter (fun u => c u = 2), ?_, fun u => decide (c u = 0), ?_⟩
    · intro u v hu hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      by_contra h
      exact hc u v (by simpa using h) (by rw [hu, hv])
    · intro u v hu hv huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      have key : ∀ a b : Fin 3, a ≠ 2 → b ≠ 2 → a ≠ b → decide (a = 0) ≠ decide (b = 0) := by
        decide
      exact key _ _ hu hv (hc u v huv)
  · rintro ⟨S, hS, b, hb⟩
    refine ⟨fun u => if u ∈ S then 2 else if b u = true then 1 else 0, ?_⟩
    intro u v huv
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · rw [hS u v hu hv] at huv
      exact absurd huv (by decide)
    · simp only [hu, hv, ite_true, ite_false]
      split <;> decide
    · simp only [hu, hv, ite_true, ite_false]
      split <;> decide
    · have h := hb u v hu hv huv
      simp only [hu, hv, ite_false]
      cases hbu : b u <;> cases hbv : b v <;> simp_all
