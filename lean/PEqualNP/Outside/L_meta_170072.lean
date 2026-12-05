import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170072 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12731870419505688816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.not, [1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 2]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
