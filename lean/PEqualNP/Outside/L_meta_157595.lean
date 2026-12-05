import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157595


end PEqualNP.Outside.L_meta_157595

theorem PEqualNP.Outside.L_meta_157595 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966928151150592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  open PEqualNP.Outside.L_meta_157595 in
  refine ⟨⟨[
      ⟨CircuitLowerBounds.GateOp.or, [1, 4]⟩,
      ⟨CircuitLowerBounds.GateOp.or, [0, 6]⟩,
      ⟨CircuitLowerBounds.GateOp.not, [7]⟩,
      ⟨CircuitLowerBounds.GateOp.or, [8, 3]⟩,
      ⟨CircuitLowerBounds.GateOp.or, [6, 9]⟩,
      ⟨CircuitLowerBounds.GateOp.not, [10]⟩,
      ⟨CircuitLowerBounds.GateOp.or, [5, 11]⟩,
      ⟨CircuitLowerBounds.GateOp.and, [12, 9]⟩
    ], 13⟩, ?_, ?_⟩
  · simp [MetaComplexity.FanInTwo]
  · simp [CircuitLowerBounds.Circuit.size]
    unfold MetaComplexity.tableIndex
    intro x
    revert x
    decide
