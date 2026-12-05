import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167656 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361788826462803205 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.not, [3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
