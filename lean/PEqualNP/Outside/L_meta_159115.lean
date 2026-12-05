import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159115

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.not, [5]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [9, 0]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.and, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159115

theorem PEqualNP.Outside.L_meta_159115 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420566497148534784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_159115.circ, PEqualNP.Outside.L_meta_159115.fan, ?_⟩
  decide
