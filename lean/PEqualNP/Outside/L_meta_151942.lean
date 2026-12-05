import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151942

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.and, [3, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 4]⟩], 12⟩

end PEqualNP.Outside.L_meta_151942

open PEqualNP.Outside.L_meta_151942 in
theorem PEqualNP.Outside.L_meta_151942 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446654648195460778 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
