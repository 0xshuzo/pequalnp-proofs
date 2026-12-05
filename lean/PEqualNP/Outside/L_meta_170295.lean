import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170295 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388628714913920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
