import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156579_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 0]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [11, 6]⟩], 12⟩

end PEqualNP.Outside.L_meta_156579_aux

theorem PEqualNP.Outside.L_meta_156579 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9851774511026309368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_156579_aux.witness, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_156579_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
