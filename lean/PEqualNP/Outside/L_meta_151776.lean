import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151776

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [4, 2]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.or, [7, 0]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [10, 3]⟩, ⟨GateOp.or, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151776

theorem PEqualNP.Outside.L_meta_151776 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073692837120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_151776.circ, PEqualNP.Outside.L_meta_151776.fan, ?_⟩
  decide
