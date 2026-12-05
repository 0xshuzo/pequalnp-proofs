import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164942_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [5, 2]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_164942_aux

theorem PEqualNP.Outside.L_meta_164942 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12970283360520713215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_164942_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_164942_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
