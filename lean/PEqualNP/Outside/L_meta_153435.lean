import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153435 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (22799468823904255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
