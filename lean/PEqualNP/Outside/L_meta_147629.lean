import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147629

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.not, [1]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147629

theorem PEqualNP.Outside.L_meta_147629 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18384538100134248447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_147629.circ, PEqualNP.Outside.L_meta_147629.fan, ?_⟩
  decide
