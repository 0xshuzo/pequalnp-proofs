import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166084 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740762256080124 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  classical
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h <;> subst h <;>
      refine ⟨by simp, by simp⟩
  · rfl
  · decide
