import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164693_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_164693_aux

theorem PEqualNP.Outside.L_meta_164693 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (33552108430504823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_164693_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_164693_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
