import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153030 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757382009852575936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  classical
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h <;> subst h <;>
      refine ⟨by simp, by simp⟩
  · rfl
  · decide
