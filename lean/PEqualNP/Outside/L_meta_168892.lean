import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168892_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [10, 4]⟩], 11⟩

end PEqualNP.Outside.L_meta_168892_aux

theorem PEqualNP.Outside.L_meta_168892 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11600991165146398720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168892_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_168892_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
