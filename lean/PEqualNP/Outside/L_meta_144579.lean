import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144579_aux

open PEqualNP.CircuitLowerBounds

def circuit : Circuit :=
  ⟨[⟨.and, [2, 5]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_144579_aux

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_144579 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641477096079615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144579_aux.circuit, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_144579_aux.circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
