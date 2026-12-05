import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140314_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140314_aux

theorem PEqualNP.Outside.L_meta_140314 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15983800445954022865 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140314_aux.witness, PEqualNP.Outside.L_meta_140314_aux.basis, by decide, ?_⟩
  decide +kernel
