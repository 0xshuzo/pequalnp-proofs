import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153786 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978492874752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  classical
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 10]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 4]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h <;> subst h <;>
      refine ⟨by simp, by simp⟩
  · rfl
  · decide
