import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157629 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (88308822573055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
