import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24625 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (r : Fin 3 → Fin n),
    (∀ u v, adj u v = adj v u) →
    (∀ x y z, adj x y = false → adj y z = false → adj x z = false) →
    (∀ v, ∃ i, adj v (r i) = false) →
    ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v
  ) := by
  intro n adj r hsym htr hcov
  choose c hc using hcov
  refine ⟨c, fun u v huv hcuv => ?_⟩
  have h1 : adj u (r (c u)) = false := hc u
  have h2 : adj (r (c v)) v = false := by rw [hsym]; exact hc v
  rw [hcuv] at h1
  have h3 := htr u (r (c v)) v h1 h2
  rw [huv] at h3
  exact Bool.noConfusion h3

