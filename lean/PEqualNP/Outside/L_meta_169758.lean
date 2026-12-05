import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169758 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073699524454 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  classical
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h <;> subst h <;>
      refine ⟨by simp, by simp⟩
  · rfl
  · decide
