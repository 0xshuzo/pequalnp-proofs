import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167373_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wCirc : Circuit :=
  ⟨[⟨GateOp.and, [1, 5]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.not, [2]⟩,
    ⟨GateOp.not, [5]⟩, ⟨GateOp.and, [9, 8]⟩, ⟨GateOp.or, [10, 7]⟩], 11⟩

theorem wCirc_computes : ∀ x : Fin 6 → Bool,
    wCirc.eval (List.ofFn x) = (18432388630838247183 : ℕ).testBit (tableIndex x) := by
  intro x
  decide +kernel +revert

theorem wCirc_fanIn : FanInTwo wCirc := by
  intro g hg
  simp only [wCirc, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp

theorem wCirc_size : wCirc.size ≤ 6 := by
  simp [wCirc, Circuit.size]

end PEqualNP.Outside.L_meta_167373_aux

theorem PEqualNP.Outside.L_meta_167373 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388630838247183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_167373_aux.wCirc, PEqualNP.Outside.L_meta_167373_aux.wCirc_fanIn, PEqualNP.Outside.L_meta_167373_aux.wCirc_size, ?_⟩
  intro x
  exact PEqualNP.Outside.L_meta_167373_aux.wCirc_computes x
