import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147323_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147323_aux

theorem PEqualNP.Outside.L_meta_147323 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446726485802741760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147323_aux.witness, PEqualNP.Outside.L_meta_147323_aux.basis, by decide, ?_⟩
  decide +kernel
