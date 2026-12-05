import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164597 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17005851681654623232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  classical
  refine ⟨⟨[
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 2]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 0]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 3]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 3]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h <;> subst h <;>
      refine ⟨by simp, by simp⟩
  · rfl
  · decide
