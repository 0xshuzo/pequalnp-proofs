import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_162768

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [11, 7]⟩], 12⟩

end PEqualNP.Outside.L_meta_162768

open PEqualNP.Outside.L_meta_162768 in
theorem PEqualNP.Outside.L_meta_162768 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756269341813033152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
