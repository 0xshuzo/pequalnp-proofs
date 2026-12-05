import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167010

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [4, 2]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.and, [8, 7]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [11, 1]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167010

theorem PEqualNP.Outside.L_meta_167010 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395259826633983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_167010.circ, PEqualNP.Outside.L_meta_167010.fan, ?_⟩
  decide
