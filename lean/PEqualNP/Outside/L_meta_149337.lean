import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149337_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149337_aux

theorem PEqualNP.Outside.L_meta_149337 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8246777495927550064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149337_aux.witness, PEqualNP.Outside.L_meta_149337_aux.basis, by decide, ?_⟩
  decide +kernel
