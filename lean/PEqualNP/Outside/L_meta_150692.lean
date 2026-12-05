import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150692

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.and, [0, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_150692

open PEqualNP.Outside.L_meta_150692 in
theorem PEqualNP.Outside.L_meta_150692 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (320012288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
