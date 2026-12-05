import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167006

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.and, [10, 1]⟩], 11⟩

end PEqualNP.Outside.L_meta_167006

theorem PEqualNP.Outside.L_meta_167006 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13891565018006716552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_167006.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_167006.witness, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
