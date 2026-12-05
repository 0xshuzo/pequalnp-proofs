import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168032

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [2, 5]⟩, ⟨GateOp.and, [6, 1]⟩, ⟨GateOp.and, [6, 7]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [11, 7]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168032

theorem PEqualNP.Outside.L_meta_168032 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974412466062082240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_168032.circ, PEqualNP.Outside.L_meta_168032.fan, ?_⟩
  decide
