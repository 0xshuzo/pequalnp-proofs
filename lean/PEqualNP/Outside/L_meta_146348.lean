import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146348

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [0, 2]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.or, [12, 9]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146348

theorem PEqualNP.Outside.L_meta_146348 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635354296268 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_146348.circ, PEqualNP.Outside.L_meta_146348.fan, ?_⟩
  decide
