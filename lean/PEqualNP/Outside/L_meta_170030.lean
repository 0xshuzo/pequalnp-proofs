import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170030

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨.and, [5, 1]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_170030

open PEqualNP.Outside.L_meta_170030 in
theorem PEqualNP.Outside.L_meta_170030 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527556027729300684 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
