import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24988 : (∀ (n m m' : ℕ),
  (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m' u v = true → PEqualNP.UniformTemplate.adj m u v = true) →
  PEqualNP.UniformTemplate.threeCol n m = true → PEqualNP.UniformTemplate.threeCol n m' = true) := by
  intro n m m' hsub h
  unfold PEqualNP.UniformTemplate.threeCol at h ⊢
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range] at h ⊢
  obtain ⟨c, hc, hall⟩ := h
  refine ⟨c, hc, fun u hu v hv => ?_⟩
  have hx := hall u hu v hv
  cases hm' : PEqualNP.UniformTemplate.adj m' u v
  · simp
  · rw [hsub u v hu hv hm'] at hx
    simpa using hx
