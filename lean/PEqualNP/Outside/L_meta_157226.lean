import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157226

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [4, 2]⟩, ⟨GateOp.or, [3, 1]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.and, [9, 0]⟩, ⟨GateOp.or, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157226

theorem PEqualNP.Outside.L_meta_157226 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11579599288639094835 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_157226.circ, PEqualNP.Outside.L_meta_157226.fan, ?_⟩
  decide
