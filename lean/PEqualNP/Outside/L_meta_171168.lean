import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171168 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18227177030481346560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.not, [1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [3]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 3]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 7]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 10]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 11]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · intro g hg
    fin_cases hg <;> exact ⟨by simp, by decide⟩
  · decide
  · decide
