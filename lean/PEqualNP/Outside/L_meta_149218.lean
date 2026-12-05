import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149218

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [2, 1]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_149218

theorem PEqualNP.Outside.L_meta_149218 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152657617789599743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_149218.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_149218.witness, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
