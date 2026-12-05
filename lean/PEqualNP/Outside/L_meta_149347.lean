import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149347_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 5]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149347_aux

theorem PEqualNP.Outside.L_meta_149347 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070223246131 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149347_aux.witness, PEqualNP.Outside.L_meta_149347_aux.basis, by decide, ?_⟩
  decide +kernel
