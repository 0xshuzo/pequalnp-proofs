import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170028 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355442855575603 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
