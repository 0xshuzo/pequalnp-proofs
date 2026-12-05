import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140297_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 7]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140297_aux

theorem PEqualNP.Outside.L_meta_140297 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (24019196586251600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_140297_aux.witness, PEqualNP.Outside.L_meta_140297_aux.basis, by decide, ?_⟩
  decide +kernel
