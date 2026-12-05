import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170769 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8463941509299172853 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  classical
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 6]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h <;> subst h <;>
      refine ⟨by simp, by simp⟩
  · rfl
  · decide
