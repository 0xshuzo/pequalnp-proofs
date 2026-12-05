import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139517_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139517_aux

theorem PEqualNP.Outside.L_meta_139517 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17725981216185734655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139517_aux.witness, PEqualNP.Outside.L_meta_139517_aux.basis, by decide, ?_⟩
  decide +kernel
