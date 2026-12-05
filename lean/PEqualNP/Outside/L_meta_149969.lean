import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149969

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [5, 0]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [1, 3]⟩, ⟨GateOp.and, [8, 7]⟩, ⟨GateOp.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149969

theorem PEqualNP.Outside.L_meta_149969 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699973487464808448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_149969.circ, PEqualNP.Outside.L_meta_149969.fan, ?_⟩
  decide
