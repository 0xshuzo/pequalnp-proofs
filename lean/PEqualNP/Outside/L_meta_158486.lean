import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158486

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [4, 2]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.or, [7, 1]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.and, [9, 5]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158486

theorem PEqualNP.Outside.L_meta_158486 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974468756711931904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_158486.circ, PEqualNP.Outside.L_meta_158486.fan, ?_⟩
  decide
