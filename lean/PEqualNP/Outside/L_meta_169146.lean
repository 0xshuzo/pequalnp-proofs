import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169146 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062513829803196415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 9]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
