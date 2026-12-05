import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155315

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.not, [5]⟩, ⟨GateOp.and, [6, 1]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [9, 0]⟩, ⟨GateOp.or, [10, 3]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155315

theorem PEqualNP.Outside.L_meta_155315 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818292661682088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_155315.circ, PEqualNP.Outside.L_meta_155315.fan, ?_⟩
  decide
