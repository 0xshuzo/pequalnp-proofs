import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168153

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.and, [1, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_168153

open PEqualNP.Outside.L_meta_168153 in
theorem PEqualNP.Outside.L_meta_168153 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8246929821237705466 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
