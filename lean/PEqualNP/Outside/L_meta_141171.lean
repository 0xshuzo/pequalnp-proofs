import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141171_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [8, 0]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141171_aux

theorem PEqualNP.Outside.L_meta_141171 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297917343403276970 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141171_aux.witness, PEqualNP.Outside.L_meta_141171_aux.basis, by decide, ?_⟩
  decide +kernel
