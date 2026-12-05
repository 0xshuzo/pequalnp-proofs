import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146344_aux

open PEqualNP.CircuitLowerBounds

def circuit : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [6, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_146344_aux

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_146344 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13479479365252201232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146344_aux.circuit, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_146344_aux.circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
