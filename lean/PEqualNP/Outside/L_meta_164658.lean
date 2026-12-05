import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164658

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 1]⟩], 11⟩

end PEqualNP.Outside.L_meta_164658

open PEqualNP.Outside.L_meta_164658 in
theorem PEqualNP.Outside.L_meta_164658 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15996748492169010687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
