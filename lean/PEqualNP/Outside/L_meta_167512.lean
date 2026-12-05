import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167512

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.or, [5, 3]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [12, 0]⟩], 13⟩

end PEqualNP.Outside.L_meta_167512

open PEqualNP.Outside.L_meta_167512 in
theorem PEqualNP.Outside.L_meta_167512 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297791999077681288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
