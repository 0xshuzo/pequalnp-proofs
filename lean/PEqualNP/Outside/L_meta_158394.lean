import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158394_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158394_aux

theorem PEqualNP.Outside.L_meta_158394 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442296759426233136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158394_aux.witness, PEqualNP.Outside.L_meta_158394_aux.basis, by decide, ?_⟩
  decide +kernel
