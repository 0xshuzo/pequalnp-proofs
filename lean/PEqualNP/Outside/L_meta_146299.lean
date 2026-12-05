import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146299

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [0, 3]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.and, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146299

theorem PEqualNP.Outside.L_meta_146299 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295577548164866722 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_146299.circ, PEqualNP.Outside.L_meta_146299.fan, ?_⟩
  decide
