import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157232

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.or, [5, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_157232

open PEqualNP.Outside.L_meta_157232 in
theorem PEqualNP.Outside.L_meta_157232 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527462203014460211 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
