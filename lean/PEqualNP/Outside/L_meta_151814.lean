import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151814 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814755297279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.not, [1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
