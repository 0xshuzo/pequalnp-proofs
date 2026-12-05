import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166574

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.or, [3, 5]⟩, ⟨.not, [5]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_166574

open PEqualNP.Outside.L_meta_166574 in
theorem PEqualNP.Outside.L_meta_166574 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603011074560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
