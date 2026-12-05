import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170891

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [2]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [11, 0]⟩], 12⟩

end PEqualNP.Outside.L_meta_170891

open PEqualNP.Outside.L_meta_170891 in
theorem PEqualNP.Outside.L_meta_170891 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (144680345676022272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
