import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164986

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [2, 5]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.and, [7, 5]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.and, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164986

theorem PEqualNP.Outside.L_meta_164986 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148820870539185935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_164986.circ, PEqualNP.Outside.L_meta_164986.fan, ?_⟩
  decide
