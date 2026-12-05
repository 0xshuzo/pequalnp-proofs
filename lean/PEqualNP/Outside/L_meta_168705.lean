import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168705 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868645024010472460 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 8]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
