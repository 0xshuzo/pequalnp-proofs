import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157460

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [1, 5]⟩, ⟨GateOp.or, [6, 0]⟩, ⟨GateOp.and, [2, 0]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [9, 7]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157460

theorem PEqualNP.Outside.L_meta_157460 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5642533480224655882 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_157460.circ, PEqualNP.Outside.L_meta_157460.fan, ?_⟩
  decide
