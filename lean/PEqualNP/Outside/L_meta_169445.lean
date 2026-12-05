import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169445 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6269291058761367296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 3]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
