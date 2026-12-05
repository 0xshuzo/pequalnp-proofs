import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157353

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [0, 3]⟩, ⟨GateOp.or, [6, 0]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [8, 5]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [11, 6]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157353

theorem PEqualNP.Outside.L_meta_157353 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249978636421103615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_157353.circ, PEqualNP.Outside.L_meta_157353.fan, ?_⟩
  decide
