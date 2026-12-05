import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148144_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [8, 2]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148144_aux

theorem PEqualNP.Outside.L_meta_148144 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443918285875836405 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_148144_aux.witness, PEqualNP.Outside.L_meta_148144_aux.basis, by decide, ?_⟩
  decide +kernel
