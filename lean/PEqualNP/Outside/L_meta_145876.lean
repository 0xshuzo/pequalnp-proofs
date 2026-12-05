import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145876

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [5, 1]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [4, 2]⟩, ⟨GateOp.and, [7, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145876

theorem PEqualNP.Outside.L_meta_145876 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432372086623236096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_145876.circ, PEqualNP.Outside.L_meta_145876.fan, ?_⟩
  decide
