import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166050

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [6, 1]⟩, ⟨GateOp.and, [4, 0]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166050

theorem PEqualNP.Outside.L_meta_166050 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527537261871855479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_166050.circ, PEqualNP.Outside.L_meta_166050.fan, ?_⟩
  decide
