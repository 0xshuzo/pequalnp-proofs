import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164305

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [3, 1]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.or, [5, 0]⟩, ⟨GateOp.or, [9, 8]⟩, ⟨GateOp.and, [10, 7]⟩, ⟨GateOp.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164305

theorem PEqualNP.Outside.L_meta_164305 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746994887623442431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_164305.circ, PEqualNP.Outside.L_meta_164305.fan, ?_⟩
  decide
