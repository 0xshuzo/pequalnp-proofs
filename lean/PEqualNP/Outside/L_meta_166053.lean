import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166053_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [4]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [10, 2]⟩], 11⟩

end PEqualNP.Outside.L_meta_166053_aux

theorem PEqualNP.Outside.L_meta_166053 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17938113228558102768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_166053_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_166053_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
