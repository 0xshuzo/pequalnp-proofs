import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166518 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (88304527671295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  classical
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h <;> subst h <;>
      refine ⟨by simp, by simp⟩
  · rfl
  · decide
