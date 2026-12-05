import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158672

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [11, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_158672

open PEqualNP.Outside.L_meta_158672 in
theorem PEqualNP.Outside.L_meta_158672 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743008557661959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
