import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156381

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.and, [5, 4]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.and, [7, 9]⟩, ⟨GateOp.and, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156381

theorem PEqualNP.Outside.L_meta_156381 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12294977068348770432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_156381.circ, PEqualNP.Outside.L_meta_156381.fan, ?_⟩
  decide
