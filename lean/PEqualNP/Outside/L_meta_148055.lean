import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148055_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148055_aux

theorem PEqualNP.Outside.L_meta_148055 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433734401534926623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148055_aux.witness, PEqualNP.Outside.L_meta_148055_aux.basis, by decide, ?_⟩
  decide +kernel
