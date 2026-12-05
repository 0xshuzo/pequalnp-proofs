import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25363 : (
  ∀ (nb ne d : ℕ) (inc : ℕ → Fin d → ℕ) (x : ℕ → ZMod 2),
    (∀ v : ℕ, v < nb → ∀ i : Fin d, inc v i < ne) →
    (∀ j : ℕ, j < ne → ((Finset.range nb ×ˢ (Finset.univ : Finset (Fin d))).filter (fun p => inc p.1 p.2 = j)).card = 2) →
    ∑ v ∈ Finset.range nb, ∑ i : Fin d, x (inc v i) = 0
  ) := by
  intro nb ne d inc x h1 h2
  rw [← Finset.sum_product' (f := fun v i => x (inc v i))]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range nb ×ˢ (Finset.univ : Finset (Fin d)))
    (t := Finset.range ne) (g := fun p => inc p.1 p.2)
    (f := fun p => x (inc p.1 p.2))]
  · apply Finset.sum_eq_zero
    intro j hj
    have hj' : j < ne := Finset.mem_range.mp hj
    have : ∀ p ∈ (Finset.range nb ×ˢ (Finset.univ : Finset (Fin d))).filter (fun p => inc p.1 p.2 = j),
        x (inc p.1 p.2) = x j := by
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, h2 j hj']
    simp only [nsmul_eq_mul]
    have : ((2:ℕ) : ZMod 2) = 0 := by decide
    rw [this, zero_mul]
  · intro p hp
    obtain ⟨hp1, _⟩ := Finset.mem_product.mp hp
    exact Finset.mem_range.mpr (h1 p.1 (Finset.mem_range.mp hp1) p.2)
