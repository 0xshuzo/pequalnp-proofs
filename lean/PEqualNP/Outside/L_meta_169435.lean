import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169435

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [5, 1]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.or, [7, 0]⟩, ⟨GateOp.and, [8, 2]⟩, ⟨GateOp.and, [9, 3]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169435

theorem PEqualNP.Outside.L_meta_169435 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2305596715924676607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_169435.circ, PEqualNP.Outside.L_meta_169435.fan, ?_⟩
  decide
