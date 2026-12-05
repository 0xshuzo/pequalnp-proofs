import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167814

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [1, 3]⟩, ⟨GateOp.and, [6, 4]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.and, [7, 5]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167814

theorem PEqualNP.Outside.L_meta_167814 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948888220030588245 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_167814.circ, PEqualNP.Outside.L_meta_167814.fan, ?_⟩
  decide
