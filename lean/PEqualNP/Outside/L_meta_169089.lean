import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169089_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [4, 1]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [6, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_169089_aux

theorem PEqualNP.Outside.L_meta_169089 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216207275931793408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_169089_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_169089_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
