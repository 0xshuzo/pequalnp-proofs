import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169289_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [12, 11]⟩], 13⟩

end PEqualNP.Outside.L_meta_169289_aux

theorem PEqualNP.Outside.L_meta_169289 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196766167432254805 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_169289_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_169289_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
