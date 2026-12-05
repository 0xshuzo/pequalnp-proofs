import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149394_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 1]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149394_aux

theorem PEqualNP.Outside.L_meta_149394 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868082074061114444 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149394_aux.witness, PEqualNP.Outside.L_meta_149394_aux.basis, by decide, ?_⟩
  decide +kernel
