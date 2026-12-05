import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152890

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.not, [4]⟩, ⟨GateOp.and, [6, 1]⟩, ⟨GateOp.or, [7, 1]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [10, 2]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152890

theorem PEqualNP.Outside.L_meta_152890 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835322972086268144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_152890.circ, PEqualNP.Outside.L_meta_152890.fan, ?_⟩
  decide
