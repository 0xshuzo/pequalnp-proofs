import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168649_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 0]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.or, [7, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_168649_aux

theorem PEqualNP.Outside.L_meta_168649 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403900888317694 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168649_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_168649_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
