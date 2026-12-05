import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145659

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [4, 0]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.and, [7, 5]⟩, ⟨GateOp.and, [8, 1]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145659

theorem PEqualNP.Outside.L_meta_145659 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757390840305287168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_145659.circ, PEqualNP.Outside.L_meta_145659.fan, ?_⟩
  decide
