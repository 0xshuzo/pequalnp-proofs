import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169249 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13480288618695334675 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
