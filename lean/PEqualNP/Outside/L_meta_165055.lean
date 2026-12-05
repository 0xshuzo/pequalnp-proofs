import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165055_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165055_aux

theorem PEqualNP.Outside.L_meta_165055 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4268070200747753471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165055_aux.witness, PEqualNP.Outside.L_meta_165055_aux.basis, by decide, ?_⟩
  decide +kernel
