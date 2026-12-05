import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170568 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592537464077 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
