import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153145

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [0, 4]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [9, 5]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153145

theorem PEqualNP.Outside.L_meta_153145 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3708489988472569856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_153145.circ, PEqualNP.Outside.L_meta_153145.fan, ?_⟩
  decide
