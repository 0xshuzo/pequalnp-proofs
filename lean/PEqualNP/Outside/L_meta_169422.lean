import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169422_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [10, 7]⟩], 11⟩

end PEqualNP.Outside.L_meta_169422_aux

theorem PEqualNP.Outside.L_meta_169422 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481340505292 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_169422_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_169422_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
