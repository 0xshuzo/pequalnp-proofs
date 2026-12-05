import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144142_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [3, 2]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [8, 4]⟩], 9⟩

end PEqualNP.Outside.L_meta_144142_aux

theorem PEqualNP.Outside.L_meta_144142 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442240476944793600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144142_aux.witness, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_144142_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
