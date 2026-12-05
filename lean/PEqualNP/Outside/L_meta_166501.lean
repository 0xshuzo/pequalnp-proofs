import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166501

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.not, [2]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [4]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_166501

open PEqualNP.Outside.L_meta_166501 in
theorem PEqualNP.Outside.L_meta_166501 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280444184559615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
