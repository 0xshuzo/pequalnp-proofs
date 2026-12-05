import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164821

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [1, 2]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [7, 0]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164821

theorem PEqualNP.Outside.L_meta_164821 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17299997520626577429 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_164821.circ, PEqualNP.Outside.L_meta_164821.fan, ?_⟩
  decide
