import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152501

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [10, 1]⟩], 11⟩

end PEqualNP.Outside.L_meta_152501

theorem PEqualNP.Outside.L_meta_152501 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (886096747448500224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_152501.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_152501.witness, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
