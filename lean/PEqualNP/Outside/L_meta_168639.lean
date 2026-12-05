import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168639

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [6, 0]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [10, 5]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168639

theorem PEqualNP.Outside.L_meta_168639 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069431430927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_168639.circ, PEqualNP.Outside.L_meta_168639.fan, ?_⟩
  decide
