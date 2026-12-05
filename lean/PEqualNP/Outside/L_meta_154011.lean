import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154011

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.not, [2]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [5]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 1]⟩], 11⟩

end PEqualNP.Outside.L_meta_154011

open PEqualNP.Outside.L_meta_154011 in
theorem PEqualNP.Outside.L_meta_154011 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757448242543198207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
