import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167176

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [4, 1]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.and, [7, 8]⟩, ⟨GateOp.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167176

theorem PEqualNP.Outside.L_meta_167176 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70988864457290751 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_167176.circ, PEqualNP.Outside.L_meta_167176.fan, ?_⟩
  decide
