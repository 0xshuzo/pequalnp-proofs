import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155349

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.or, [5, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_155349

open PEqualNP.Outside.L_meta_155349 in
theorem PEqualNP.Outside.L_meta_155349 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (263883596034048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
