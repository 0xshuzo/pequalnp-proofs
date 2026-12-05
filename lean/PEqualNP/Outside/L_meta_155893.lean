import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155893

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.or, [4, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 0]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_155893

open PEqualNP.Outside.L_meta_155893 in
theorem PEqualNP.Outside.L_meta_155893 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398855211265643861 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
