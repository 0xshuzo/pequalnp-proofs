import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152997 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967005443850154 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  classical
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 3]⟩], 10⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h <;> subst h <;>
      refine ⟨by simp, by simp⟩
  · rfl
  · decide
