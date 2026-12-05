import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157615

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157615

theorem PEqualNP.Outside.L_meta_157615 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987178197214944597 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_157615.circ, PEqualNP.Outside.L_meta_157615.fan, ?_⟩
  decide
