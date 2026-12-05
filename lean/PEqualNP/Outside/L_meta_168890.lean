import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168890

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.not, [2]⟩, ⟨.not, [4]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [7, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_168890

open PEqualNP.Outside.L_meta_168890 in
theorem PEqualNP.Outside.L_meta_168890 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1012763523539668751 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
