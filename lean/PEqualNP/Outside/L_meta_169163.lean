import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169163_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [11, 2]⟩], 12⟩

end PEqualNP.Outside.L_meta_169163_aux

theorem PEqualNP.Outside.L_meta_169163 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641480329941200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_169163_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_169163_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
