import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145464

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [9, 11]⟩
  ], 12⟩

theorem witness_fanInTwo : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_145464

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145464 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18435765797996003152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_145464.witness, PEqualNP.Outside.L_meta_145464.witness_fanInTwo, by decide, ?_⟩
  decide +kernel
