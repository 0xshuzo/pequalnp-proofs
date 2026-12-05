import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146269

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.not, [4]⟩, ⟨.and, [2, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 6]⟩], 11⟩

end PEqualNP.Outside.L_meta_146269

open PEqualNP.Outside.L_meta_146269 in
theorem PEqualNP.Outside.L_meta_146269 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (720857411228860415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
