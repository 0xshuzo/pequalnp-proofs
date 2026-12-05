import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154088 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8070573679429349376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 3]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
