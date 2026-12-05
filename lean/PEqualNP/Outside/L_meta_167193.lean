import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167193 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12585880942023411720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.not, [2]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 6]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 7]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 8]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 3]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 4]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    fin_cases hg <;> exact ⟨by simp, by decide⟩
  · decide
  · decide
