import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153835

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [0, 2]⟩, ⟨GateOp.and, [7, 6]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153835

theorem PEqualNP.Outside.L_meta_153835 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (83889301245132 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_153835.circ, PEqualNP.Outside.L_meta_153835.fan, ?_⟩
  decide
