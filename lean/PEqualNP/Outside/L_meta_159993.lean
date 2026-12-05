import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159993

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.not, [1]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.and, [7, 5]⟩, ⟨GateOp.and, [8, 2]⟩, ⟨GateOp.and, [4, 3]⟩, ⟨GateOp.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159993

theorem PEqualNP.Outside.L_meta_159993 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18383729005015597056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_159993.circ, PEqualNP.Outside.L_meta_159993.fan, ?_⟩
  decide
