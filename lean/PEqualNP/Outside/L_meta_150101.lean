import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150101

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.not, [2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 4]⟩], 11⟩

end PEqualNP.Outside.L_meta_150101

open PEqualNP.Outside.L_meta_150101 in
theorem PEqualNP.Outside.L_meta_150101 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446475797167276032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
