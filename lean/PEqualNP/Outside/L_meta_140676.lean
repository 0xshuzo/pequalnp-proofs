import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140676_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_140676_aux

theorem PEqualNP.Outside.L_meta_140676 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2522898712636891907 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_140676_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_140676_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
