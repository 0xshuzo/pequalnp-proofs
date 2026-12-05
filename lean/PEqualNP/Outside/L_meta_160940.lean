import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160940_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [12, 11]⟩], 13⟩

end PEqualNP.Outside.L_meta_160940_aux

theorem PEqualNP.Outside.L_meta_160940 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592571211758 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_160940_aux.witness, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_160940_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
