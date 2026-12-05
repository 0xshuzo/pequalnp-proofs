import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158499 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18393901841214603264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [0]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 7]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · intro g hg
    fin_cases hg <;> exact ⟨by simp, by decide⟩
  · decide
  · decide
