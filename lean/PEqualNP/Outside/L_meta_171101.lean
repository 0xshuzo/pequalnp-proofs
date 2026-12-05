import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171101_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [10, 2]⟩], 11⟩

end PEqualNP.Outside.L_meta_171101_aux

theorem PEqualNP.Outside.L_meta_171101 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361658038237330672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_171101_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_171101_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
