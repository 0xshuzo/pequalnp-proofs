import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139581_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [3, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139581_aux

theorem PEqualNP.Outside.L_meta_139581 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699749187159851008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139581_aux.witness, PEqualNP.Outside.L_meta_139581_aux.basis, by decide, ?_⟩
  decide +kernel
