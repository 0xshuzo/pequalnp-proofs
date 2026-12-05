import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167054

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [5, 0]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.and, [10, 6]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167054

theorem PEqualNP.Outside.L_meta_167054 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170081849540608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_167054.circ, PEqualNP.Outside.L_meta_167054.fan, ?_⟩
  decide
