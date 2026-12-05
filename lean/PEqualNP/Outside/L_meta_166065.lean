import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166065


end PEqualNP.Outside.L_meta_166065

theorem PEqualNP.Outside.L_meta_166065 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4304099544229690299 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  open PEqualNP.Outside.L_meta_166065 in
  refine ⟨{ gates := [⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3,2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7,6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1,8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩], output := 10 }, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> (constructor <;> simp)
  · decide
  · decide
