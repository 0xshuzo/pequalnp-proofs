import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168144_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wCirc : Circuit :=
  ⟨[⟨GateOp.not, [0]⟩, ⟨GateOp.and, [6, 3]⟩, ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [9, 2]⟩, ⟨GateOp.and, [8, 3]⟩,
    ⟨GateOp.or, [11, 10]⟩], 12⟩

theorem wCirc_computes : ∀ x : Fin 6 → Bool,
    wCirc.eval (List.ofFn x) = (18442521884544268960 : ℕ).testBit (tableIndex x) := by
  intro x
  decide +kernel +revert

theorem wCirc_fanIn : FanInTwo wCirc := by
  intro g hg
  simp only [wCirc, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp

theorem wCirc_size : wCirc.size ≤ 7 := by
  simp [wCirc, Circuit.size]

end PEqualNP.Outside.L_meta_168144_aux

theorem PEqualNP.Outside.L_meta_168144 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521884544268960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_168144_aux.wCirc,
    PEqualNP.Outside.L_meta_168144_aux.wCirc_fanIn,
    PEqualNP.Outside.L_meta_168144_aux.wCirc_size, ?_⟩
  intro x
  exact PEqualNP.Outside.L_meta_168144_aux.wCirc_computes x
