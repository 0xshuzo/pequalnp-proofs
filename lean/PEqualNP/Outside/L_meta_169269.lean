import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169269_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [2, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_169269_aux

theorem PEqualNP.Outside.L_meta_169269 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16933511418622241514 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_169269_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_169269_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
