import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168209

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [4, 0]⟩, ⟨GateOp.and, [5, 7]⟩, ⟨GateOp.and, [6, 8]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [10, 7]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168209

theorem PEqualNP.Outside.L_meta_168209 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2814752630374400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_168209.circ, PEqualNP.Outside.L_meta_168209.fan, ?_⟩
  decide
