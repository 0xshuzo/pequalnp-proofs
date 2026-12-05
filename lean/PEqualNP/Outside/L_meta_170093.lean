import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170093_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 1]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [7, 8]⟩], 9⟩

lemma witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170093_aux

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_170093 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18206066067869593760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_170093_aux.witness,
    PEqualNP.Outside.L_meta_170093_aux.witness_fanInTwo, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
