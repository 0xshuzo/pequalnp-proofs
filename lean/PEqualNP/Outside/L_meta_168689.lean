import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168689_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_168689_aux

theorem PEqualNP.Outside.L_meta_168689 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3038249729774979080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168689_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_168689_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
