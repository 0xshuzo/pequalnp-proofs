import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146022

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [2, 1]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.and, [7, 5]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.or, [9, 8]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146022

theorem PEqualNP.Outside.L_meta_146022 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740556131332096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_146022.circ, PEqualNP.Outside.L_meta_146022.fan, ?_⟩
  decide
