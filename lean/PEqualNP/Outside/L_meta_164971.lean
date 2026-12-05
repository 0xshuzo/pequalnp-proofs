import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164971

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [0, 3]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [6, 7]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.and, [9, 6]⟩, ⟨GateOp.or, [10, 2]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164971

theorem PEqualNP.Outside.L_meta_164971 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082228416801732848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_164971.circ, PEqualNP.Outside.L_meta_164971.fan, ?_⟩
  decide
