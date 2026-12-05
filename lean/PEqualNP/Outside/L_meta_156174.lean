import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156174

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [1, 3]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [5, 8]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156174

theorem PEqualNP.Outside.L_meta_156174 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086450605872315050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_156174.circ, PEqualNP.Outside.L_meta_156174.fan, ?_⟩
  decide
