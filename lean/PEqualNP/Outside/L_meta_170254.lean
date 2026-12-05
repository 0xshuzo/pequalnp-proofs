import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170254

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [11, 8]⟩], 12⟩

end PEqualNP.Outside.L_meta_170254

theorem PEqualNP.Outside.L_meta_170254 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398705680536392788 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_170254.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_170254.witness, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
