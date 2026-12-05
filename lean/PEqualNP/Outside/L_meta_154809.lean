import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154809 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3458820807956902707 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  classical
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h <;> subst h <;>
      refine ⟨by simp, by simp⟩
  · rfl
  · decide
