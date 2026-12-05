import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170729


end PEqualNP.Outside.L_meta_170729

theorem PEqualNP.Outside.L_meta_170729 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744008425996288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  open PEqualNP.Outside.L_meta_170729 in
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
