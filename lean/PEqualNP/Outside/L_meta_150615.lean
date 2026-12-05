import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150615

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.and, [5, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [10, 0]⟩,
    ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_150615

open PEqualNP.Outside.L_meta_150615 in
theorem PEqualNP.Outside.L_meta_150615 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925446035963921 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
