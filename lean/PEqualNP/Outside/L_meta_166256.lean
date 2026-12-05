import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166256


end PEqualNP.Outside.L_meta_166256

theorem PEqualNP.Outside.L_meta_166256 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3038287078810593792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  open PEqualNP.Outside.L_meta_166256 in
  refine ⟨{ gates := [{ op := CircuitLowerBounds.GateOp.not, inputs := [0] }, { op := CircuitLowerBounds.GateOp.and, inputs := [2, 1] }, { op := CircuitLowerBounds.GateOp.or, inputs := [3, 6] }, { op := CircuitLowerBounds.GateOp.or, inputs := [7, 6] }, { op := CircuitLowerBounds.GateOp.or, inputs := [4, 8] }, { op := CircuitLowerBounds.GateOp.not, inputs := [9] }, { op := CircuitLowerBounds.GateOp.and, inputs := [10, 11] }], output := 12 }, ?_⟩
  unfold MetaComplexity.FanInTwo
  simp [CircuitLowerBounds.Circuit.size]
  decide
