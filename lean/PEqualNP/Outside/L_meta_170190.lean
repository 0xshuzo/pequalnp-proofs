import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170190 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403896627036674 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
