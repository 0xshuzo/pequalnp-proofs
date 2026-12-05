import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145467

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.and, [7, 6]⟩, ⟨GateOp.and, [8, 0]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145467

theorem PEqualNP.Outside.L_meta_145467 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459565876494598144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_145467.circ, PEqualNP.Outside.L_meta_145467.fan, ?_⟩
  decide
