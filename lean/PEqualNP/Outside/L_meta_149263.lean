import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149263_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149263_aux

theorem PEqualNP.Outside.L_meta_149263 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214563038207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_149263_aux.witness, PEqualNP.Outside.L_meta_149263_aux.basis, by decide, ?_⟩
  decide +kernel
