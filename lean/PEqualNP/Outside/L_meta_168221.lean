import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168221

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.not, [4]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 0]⟩], 12⟩

end PEqualNP.Outside.L_meta_168221

open PEqualNP.Outside.L_meta_168221 in
theorem PEqualNP.Outside.L_meta_168221 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321829887361937151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
