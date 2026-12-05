import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168694

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.and, [7, 5]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [10, 9]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.or, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168694

theorem PEqualNP.Outside.L_meta_168694 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6917350757865182549 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_168694.circ, PEqualNP.Outside.L_meta_168694.fan, ?_⟩
  decide
