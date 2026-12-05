import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167936

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.or, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [11, 8]⟩], 12⟩

end PEqualNP.Outside.L_meta_167936

open PEqualNP.Outside.L_meta_167936 in
theorem PEqualNP.Outside.L_meta_167936 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961131487298050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
