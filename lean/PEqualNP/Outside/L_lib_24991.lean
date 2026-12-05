import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24991_aux

open PEqualNP.UniformTemplate

theorem main :
  ∀ (n m : ℕ),
    (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = false) →
    PEqualNP.UniformTemplate.threeCol n m = true := by
  intro n m h
  unfold threeCol
  rw [List.any_eq_true]
  refine ⟨0, List.mem_range.2 (pow_pos (by norm_num) n), ?_⟩
  rw [List.all_eq_true]
  intro u hu
  rw [List.all_eq_true]
  intro v hv
  rw [List.mem_range] at hu hv
  simp [h u v hu hv]

end PEqualNP.Outside.L_lib_24991_aux

theorem PEqualNP.Outside.L_lib_24991 :
  ∀ (n m : ℕ),
    (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = false) →
    PEqualNP.UniformTemplate.threeCol n m = true := by
  exact PEqualNP.Outside.L_lib_24991_aux.main
