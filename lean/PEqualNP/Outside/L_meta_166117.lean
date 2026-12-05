import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166117_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [3]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.and, [11, 4]⟩], 12⟩

end PEqualNP.Outside.L_meta_166117_aux

theorem PEqualNP.Outside.L_meta_166117 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17363628367369207808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166117_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_166117_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
