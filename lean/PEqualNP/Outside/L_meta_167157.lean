import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167157

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [5, 4]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [9, 0]⟩, ⟨GateOp.and, [10, 0]⟩, ⟨GateOp.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167157

theorem PEqualNP.Outside.L_meta_167157 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149102298270662645 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_167157.circ, PEqualNP.Outside.L_meta_167157.fan, ?_⟩
  decide
