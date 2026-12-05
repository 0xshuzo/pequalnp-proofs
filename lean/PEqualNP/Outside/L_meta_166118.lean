import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166118_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [4, 3]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_166118_aux

theorem PEqualNP.Outside.L_meta_166118 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9268584644341702816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166118_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_166118_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
