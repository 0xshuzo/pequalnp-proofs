import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154657

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [2, 1]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.or, [7, 0]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [10, 3]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154657

theorem PEqualNP.Outside.L_meta_154657 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72058693834772736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_154657.circ, PEqualNP.Outside.L_meta_154657.fan, ?_⟩
  decide
