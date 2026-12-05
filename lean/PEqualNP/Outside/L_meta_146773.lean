import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146773

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.not, [2]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.or, [7, 1]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146773

theorem PEqualNP.Outside.L_meta_146773 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288822045240363658 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_146773.circ, PEqualNP.Outside.L_meta_146773.fan, ?_⟩
  decide
