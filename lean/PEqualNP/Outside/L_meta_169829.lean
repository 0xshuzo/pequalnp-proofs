import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169829

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.not, [3]⟩, ⟨.not, [6]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [7, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_169829

open PEqualNP.Outside.L_meta_169829 in
theorem PEqualNP.Outside.L_meta_169829 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776187797405712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
