import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156348

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [4, 2]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [9, 1]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156348

theorem PEqualNP.Outside.L_meta_156348 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395259017985996 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_156348.circ, PEqualNP.Outside.L_meta_156348.fan, ?_⟩
  decide
