import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153022 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422817605466783488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 3]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
