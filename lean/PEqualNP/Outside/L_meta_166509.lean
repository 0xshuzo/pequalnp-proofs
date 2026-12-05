import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166509 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014673391594437290 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
