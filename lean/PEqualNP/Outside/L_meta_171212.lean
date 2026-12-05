import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171212_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [1]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [10, 0]⟩], 11⟩

end PEqualNP.Outside.L_meta_171212_aux

theorem PEqualNP.Outside.L_meta_171212 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427322002532117162 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_171212_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_171212_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
