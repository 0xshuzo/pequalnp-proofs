import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170060

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [5, 1]⟩, ⟨GateOp.and, [6, 3]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [8, 7]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170060

theorem PEqualNP.Outside.L_meta_170060 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978489535488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_170060.circ, PEqualNP.Outside.L_meta_170060.fan, ?_⟩
  decide
