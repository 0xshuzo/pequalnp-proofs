import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139614_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [1, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139614_aux

theorem PEqualNP.Outside.L_meta_139614 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699974363705298124 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139614_aux.witness, PEqualNP.Outside.L_meta_139614_aux.basis, by decide, ?_⟩
  decide +kernel
