import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155319_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.and, [11, 1]⟩,
    ⟨.or, [12, 3]⟩], 13⟩

end PEqualNP.Outside.L_meta_155319_aux

theorem PEqualNP.Outside.L_meta_155319 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966910954569480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_155319_aux.witness, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_155319_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
