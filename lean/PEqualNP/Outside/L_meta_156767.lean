import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156767

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.and, [2, 3]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 1]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [12, 6]⟩], 13⟩

end PEqualNP.Outside.L_meta_156767

open PEqualNP.Outside.L_meta_156767 in
theorem PEqualNP.Outside.L_meta_156767 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17601461820806986956 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
