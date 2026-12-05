import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150912 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442520853841244160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
