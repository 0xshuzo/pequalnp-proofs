import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168733

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [3, 1]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [7, 5]⟩, ⟨GateOp.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168733

theorem PEqualNP.Outside.L_meta_168733 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216922725856051200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_168733.circ, PEqualNP.Outside.L_meta_168733.fan, ?_⟩
  decide
