import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152027

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [5, 2]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.or, [8, 3]⟩, ⟨GateOp.or, [9, 0]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152027

theorem PEqualNP.Outside.L_meta_152027 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427603483231256511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_152027.circ, PEqualNP.Outside.L_meta_152027.fan, ?_⟩
  decide
