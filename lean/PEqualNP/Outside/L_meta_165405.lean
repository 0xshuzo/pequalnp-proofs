import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165405

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [3, 1]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_165405

theorem PEqualNP.Outside.L_meta_165405 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1098822010902924492 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_165405.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_165405.witness, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
