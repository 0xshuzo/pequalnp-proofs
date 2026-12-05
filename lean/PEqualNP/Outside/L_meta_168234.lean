import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168234_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [5, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [10, 1]⟩], 11⟩

end PEqualNP.Outside.L_meta_168234_aux

theorem PEqualNP.Outside.L_meta_168234 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (904111422987603084 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168234_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_168234_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
