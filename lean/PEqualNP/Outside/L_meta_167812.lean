import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167812

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.and, [3, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_167812

open PEqualNP.Outside.L_meta_167812 in
theorem PEqualNP.Outside.L_meta_167812 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428954803439714496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
