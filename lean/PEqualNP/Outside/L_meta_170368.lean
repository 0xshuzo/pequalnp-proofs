import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170368

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.and, [5, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_170368

open PEqualNP.Outside.L_meta_170368 in
theorem PEqualNP.Outside.L_meta_170368 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635893469184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
