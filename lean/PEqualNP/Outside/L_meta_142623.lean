import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142623_aux

open PEqualNP.CircuitLowerBounds

def circuit : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [0, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_142623_aux

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_142623 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043209519169535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142623_aux.circuit, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_142623_aux.circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
