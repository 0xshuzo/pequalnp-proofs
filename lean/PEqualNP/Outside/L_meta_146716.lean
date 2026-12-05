import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146716

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.or, [7, 0]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146716

theorem PEqualNP.Outside.L_meta_146716 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (367935531775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_146716.circ, PEqualNP.Outside.L_meta_146716.fan, ?_⟩
  decide
