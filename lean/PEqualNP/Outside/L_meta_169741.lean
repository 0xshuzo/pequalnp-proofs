import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169741

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [1, 0]⟩, ⟨GateOp.or, [9, 8]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169741

theorem PEqualNP.Outside.L_meta_169741 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446616032144493451 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_169741.circ, PEqualNP.Outside.L_meta_169741.fan, ?_⟩
  decide
