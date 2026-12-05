import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153276

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [3, 4]⟩, ⟨GateOp.and, [1, 5]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [12, 8]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153276

theorem PEqualNP.Outside.L_meta_153276 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2522015789901414399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_153276.circ, PEqualNP.Outside.L_meta_153276.fan, ?_⟩
  decide
