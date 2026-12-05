import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152360 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158786380669450240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 3]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
