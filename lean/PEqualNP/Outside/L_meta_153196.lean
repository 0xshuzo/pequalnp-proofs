import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153196

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_153196

open PEqualNP.Outside.L_meta_153196 in
theorem PEqualNP.Outside.L_meta_153196 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743665435013280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
