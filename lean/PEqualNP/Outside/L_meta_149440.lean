import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149440

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [5, 0]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.and, [7, 5]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.and, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149440

theorem PEqualNP.Outside.L_meta_149440 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13890439102199549132 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_149440.circ, PEqualNP.Outside.L_meta_149440.fan, ?_⟩
  decide
