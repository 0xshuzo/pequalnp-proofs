import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171158

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.not, [0]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [1]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_171158

open PEqualNP.Outside.L_meta_171158 in
theorem PEqualNP.Outside.L_meta_171158 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3691600652351307775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
