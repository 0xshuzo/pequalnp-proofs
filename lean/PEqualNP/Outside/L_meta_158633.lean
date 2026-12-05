import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158633_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.or, [11, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158633_aux

theorem PEqualNP.Outside.L_meta_158633 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723165736273510400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158633_aux.witness, PEqualNP.Outside.L_meta_158633_aux.basis, by decide, ?_⟩
  decide +kernel
