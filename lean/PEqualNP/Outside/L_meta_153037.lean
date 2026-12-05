import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153037

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [4, 0]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.and, [8, 5]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [11, 3]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153037

theorem PEqualNP.Outside.L_meta_153037 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13474826161041191680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_153037.circ, PEqualNP.Outside.L_meta_153037.fan, ?_⟩
  decide
