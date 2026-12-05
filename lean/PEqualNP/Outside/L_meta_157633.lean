import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157633

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [0]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_157633

theorem PEqualNP.Outside.L_meta_157633 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776119066787840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_157633.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_157633.witness, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
