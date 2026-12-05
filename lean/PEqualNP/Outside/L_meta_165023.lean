import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165023_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_165023_aux

theorem PEqualNP.Outside.L_meta_165023 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12150711798940565503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165023_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_165023_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
