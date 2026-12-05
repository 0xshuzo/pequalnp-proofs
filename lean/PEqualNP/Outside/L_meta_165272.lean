import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165272

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [6, 4]⟩, ⟨GateOp.and, [7, 5]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [9, 1]⟩, ⟨GateOp.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165272

theorem PEqualNP.Outside.L_meta_165272 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18157162617669628723 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_165272.circ, PEqualNP.Outside.L_meta_165272.fan, ?_⟩
  decide
