import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149785

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.not, [0]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.and, [8, 5]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.and, [5, 10]⟩, ⟨GateOp.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149785

theorem PEqualNP.Outside.L_meta_149785 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (48132221017522175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_149785.circ, PEqualNP.Outside.L_meta_149785.fan, ?_⟩
  decide
