import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157428

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.not, [2]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [10, 2]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 0]⟩], 13⟩

end PEqualNP.Outside.L_meta_157428

open PEqualNP.Outside.L_meta_157428 in
theorem PEqualNP.Outside.L_meta_157428 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659530246663416490 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
