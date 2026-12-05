import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158482_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_158482_aux

theorem PEqualNP.Outside.L_meta_158482 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (938156097595047936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_158482_aux.witness, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_158482_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
