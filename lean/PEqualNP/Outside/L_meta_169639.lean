import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169639 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71870672782974975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
