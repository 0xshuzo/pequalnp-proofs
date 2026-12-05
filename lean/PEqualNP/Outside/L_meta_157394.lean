import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157394

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.not, [2]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.and, [1, 0]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.and, [11, 7]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157394

theorem PEqualNP.Outside.L_meta_157394 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379058176542607368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_157394.circ, PEqualNP.Outside.L_meta_157394.fan, ?_⟩
  decide
