import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169206 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11578649776049029120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 8]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
