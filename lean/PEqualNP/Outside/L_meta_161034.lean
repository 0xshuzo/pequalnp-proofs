import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161034

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [5, 2]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_161034

theorem PEqualNP.Outside.L_meta_161034 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297735558744003925 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_161034.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_161034.witness, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
