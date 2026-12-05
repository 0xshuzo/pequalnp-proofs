import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153510 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17938111029736963324 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 2]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
