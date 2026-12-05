import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157620_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_157620_aux

theorem PEqualNP.Outside.L_meta_157620 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71837691712372735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_157620_aux.witness, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_157620_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
