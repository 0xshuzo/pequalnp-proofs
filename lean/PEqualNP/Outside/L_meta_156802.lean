import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156802

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.and, [1, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 6]⟩], 11⟩

end PEqualNP.Outside.L_meta_156802

open PEqualNP.Outside.L_meta_156802 in
theorem PEqualNP.Outside.L_meta_156802 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738254957115342848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
