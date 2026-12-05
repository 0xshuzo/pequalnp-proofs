import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166979


end PEqualNP.Outside.L_meta_166979

theorem PEqualNP.Outside.L_meta_166979 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9857441696600555520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  open PEqualNP.Outside.L_meta_166979 in
  refine ⟨({ gates := [{ op := CircuitLowerBounds.GateOp.not, inputs := [3] }, { op := CircuitLowerBounds.GateOp.or, inputs := [6,0] }, { op := CircuitLowerBounds.GateOp.not, inputs := [4] }, { op := CircuitLowerBounds.GateOp.or, inputs := [1,8] }, { op := CircuitLowerBounds.GateOp.and, inputs := [9,5] }, { op := CircuitLowerBounds.GateOp.and, inputs := [10,7] }], output := 11 }), ?_, ?_, ?_⟩
  · unfold MetaComplexity.FanInTwo
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by simp, by decide⟩
  · decide
  · decide
