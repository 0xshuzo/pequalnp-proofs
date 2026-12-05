import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169006

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [2, 1]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169006

theorem PEqualNP.Outside.L_meta_169006 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814741905440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_169006.circ, PEqualNP.Outside.L_meta_169006.fan, ?_⟩
  decide
