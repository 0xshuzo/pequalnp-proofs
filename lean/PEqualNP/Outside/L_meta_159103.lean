import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159103

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [5, 1]⟩, ⟨GateOp.and, [4, 5]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.and, [0, 3]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.and, [9, 10]⟩, ⟨GateOp.and, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159103

theorem PEqualNP.Outside.L_meta_159103 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2449958199571286016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_159103.circ, PEqualNP.Outside.L_meta_159103.fan, ?_⟩
  decide
