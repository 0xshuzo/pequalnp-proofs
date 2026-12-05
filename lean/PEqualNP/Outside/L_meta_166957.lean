import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166957 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226345803934399989 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
