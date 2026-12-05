import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152443 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153711995340236968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.not, [3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
