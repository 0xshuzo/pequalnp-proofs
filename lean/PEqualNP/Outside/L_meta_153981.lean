import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153981 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369900232489893100 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
