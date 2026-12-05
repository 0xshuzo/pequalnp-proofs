import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157634_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157634_aux

theorem PEqualNP.Outside.L_meta_157634 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361771507812484421 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_157634_aux.witness, PEqualNP.Outside.L_meta_157634_aux.basis, by decide, ?_⟩
  decide +kernel
