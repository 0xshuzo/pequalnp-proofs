import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158202

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [4, 2]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.or, [8, 3]⟩, ⟨GateOp.and, [9, 1]⟩, ⟨GateOp.and, [10, 6]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158202

theorem PEqualNP.Outside.L_meta_158202 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13853072457017065472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_158202.circ, PEqualNP.Outside.L_meta_158202.fan, ?_⟩
  decide
