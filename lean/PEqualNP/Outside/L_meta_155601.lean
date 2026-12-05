import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155601

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [3, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [10, 6]⟩], 11⟩

end PEqualNP.Outside.L_meta_155601

theorem PEqualNP.Outside.L_meta_155601 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14767528509315219504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_155601.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_155601.witness, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
