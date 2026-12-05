import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160003_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [12, 11]⟩], 13⟩

end PEqualNP.Outside.L_meta_160003_aux

theorem PEqualNP.Outside.L_meta_160003 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17293804976648159232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_160003_aux.witness, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_160003_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
