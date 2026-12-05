import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152908 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149102338268262400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 11]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
