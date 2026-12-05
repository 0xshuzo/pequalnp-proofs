import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156106

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [10, 4]⟩], 11⟩

end PEqualNP.Outside.L_meta_156106

theorem PEqualNP.Outside.L_meta_156106 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17908563921066262528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_156106.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_156106.witness, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
