import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165442

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [4, 3]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [8, 2]⟩, ⟨GateOp.or, [9, 0]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165442

theorem PEqualNP.Outside.L_meta_165442 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12320435686484933370 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_165442.circ, PEqualNP.Outside.L_meta_165442.fan, ?_⟩
  decide
