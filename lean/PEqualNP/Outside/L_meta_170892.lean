import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170892

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [10, 6]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170892

theorem PEqualNP.Outside.L_meta_170892 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723554673188317 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_170892.circ, PEqualNP.Outside.L_meta_170892.fan, ?_⟩
  decide
