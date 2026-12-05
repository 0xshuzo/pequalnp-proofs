import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140623_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [4, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140623_aux

theorem PEqualNP.Outside.L_meta_140623 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229445395983826944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140623_aux.witness, PEqualNP.Outside.L_meta_140623_aux.basis, by decide, ?_⟩
  decide +kernel
