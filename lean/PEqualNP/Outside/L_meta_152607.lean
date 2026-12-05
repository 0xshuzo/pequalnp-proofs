import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152607

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [6, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_152607

theorem PEqualNP.Outside.L_meta_152607 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17870283325566877696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_152607.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_152607.witness, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
