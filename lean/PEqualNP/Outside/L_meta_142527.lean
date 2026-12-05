import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142527_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [6, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142527_aux

theorem PEqualNP.Outside.L_meta_142527 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148895926524396612 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142527_aux.witness, PEqualNP.Outside.L_meta_142527_aux.basis, by decide, ?_⟩
  decide +kernel
