import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159399_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159399_aux

theorem PEqualNP.Outside.L_meta_159399 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085048724341413205 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159399_aux.witness, PEqualNP.Outside.L_meta_159399_aux.basis, by decide, ?_⟩
  decide +kernel
