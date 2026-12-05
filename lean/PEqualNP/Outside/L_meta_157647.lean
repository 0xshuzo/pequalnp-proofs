import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157647 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527556026583941120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
