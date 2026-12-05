import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164797_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [5, 1]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_164797_aux

theorem PEqualNP.Outside.L_meta_164797 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687728033529856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_164797_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_164797_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
