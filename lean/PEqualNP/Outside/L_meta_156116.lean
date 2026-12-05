import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156116

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.and, [0, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_156116

open PEqualNP.Outside.L_meta_156116 in
theorem PEqualNP.Outside.L_meta_156116 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446657975936123008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
