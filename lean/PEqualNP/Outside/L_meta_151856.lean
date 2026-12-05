import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151856

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [1, 2]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.and, [7, 5]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [11, 0]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151856

theorem PEqualNP.Outside.L_meta_151856 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527616736014090175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_151856.circ, PEqualNP.Outside.L_meta_151856.fan, ?_⟩
  decide
