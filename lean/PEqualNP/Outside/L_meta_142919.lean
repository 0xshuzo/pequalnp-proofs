import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142919_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [8, 6]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142919_aux

theorem PEqualNP.Outside.L_meta_142919 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15372427467727164757 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142919_aux.witness, PEqualNP.Outside.L_meta_142919_aux.basis, by decide, ?_⟩
  decide +kernel
