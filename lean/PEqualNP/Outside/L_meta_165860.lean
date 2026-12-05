import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165860_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.and, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_165860_aux

theorem PEqualNP.Outside.L_meta_165860 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723392897928004098 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_165860_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_165860_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
