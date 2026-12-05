import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169189_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [5, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [9, 2]⟩], 10⟩

end PEqualNP.Outside.L_meta_169189_aux

theorem PEqualNP.Outside.L_meta_169189 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339070224059629696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_169189_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_169189_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
