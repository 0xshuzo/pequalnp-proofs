import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154396

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.or, [3, 5]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_154396

open PEqualNP.Outside.L_meta_154396 in
theorem PEqualNP.Outside.L_meta_154396 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557642819669327871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
