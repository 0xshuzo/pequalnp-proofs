import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142894_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142894_aux

theorem PEqualNP.Outside.L_meta_142894 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085366475361877775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142894_aux.witness, PEqualNP.Outside.L_meta_142894_aux.basis, by decide, ?_⟩
  decide +kernel
