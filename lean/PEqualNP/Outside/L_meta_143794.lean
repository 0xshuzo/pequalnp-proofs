import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143794_aux

open PEqualNP.CircuitLowerBounds

def circuit : Circuit :=
  ⟨[⟨.not, [2]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [1, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_143794_aux

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_143794 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446691078108073932 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143794_aux.circuit, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_143794_aux.circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
