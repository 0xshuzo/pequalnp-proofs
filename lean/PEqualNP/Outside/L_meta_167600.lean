import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167600

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [4, 1]⟩, ⟨GateOp.and, [6, 3]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167600

theorem PEqualNP.Outside.L_meta_167600 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14916766394254295040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_167600.circ, PEqualNP.Outside.L_meta_167600.fan, ?_⟩
  decide
