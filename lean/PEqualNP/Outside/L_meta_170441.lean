import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170441 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302683865476510208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 3]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
