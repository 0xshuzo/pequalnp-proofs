import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143563 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (150119987579016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 0]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
