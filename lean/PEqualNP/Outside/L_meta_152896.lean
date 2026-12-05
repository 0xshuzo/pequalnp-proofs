import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152896 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222189079311167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
