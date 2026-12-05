import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158041

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.and, [4, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 5]⟩], 10⟩

end PEqualNP.Outside.L_meta_158041

open PEqualNP.Outside.L_meta_158041 in
theorem PEqualNP.Outside.L_meta_158041 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14762199094847864832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
