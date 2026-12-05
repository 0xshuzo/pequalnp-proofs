import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153379

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.not, [5]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153379

theorem PEqualNP.Outside.L_meta_153379 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974415778020847599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_153379.circ, PEqualNP.Outside.L_meta_153379.fan, ?_⟩
  decide
