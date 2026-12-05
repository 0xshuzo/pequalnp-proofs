import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171324_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171324_aux

theorem PEqualNP.Outside.L_meta_171324 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958930132300000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_171324_aux.witness, PEqualNP.Outside.L_meta_171324_aux.basis, by decide, ?_⟩
  decide +kernel
