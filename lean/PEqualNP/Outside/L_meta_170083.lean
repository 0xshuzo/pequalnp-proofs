import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170083 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723538015190264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 2]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
