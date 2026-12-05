import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150977

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.or, [3, 5]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_150977

open PEqualNP.Outside.L_meta_150977 in
theorem PEqualNP.Outside.L_meta_150977 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977906279983667 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
