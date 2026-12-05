import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143271

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [1, 8]⟩
  ], 9⟩

theorem witness_fanInTwo : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_143271

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143271 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388776879521774 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143271.witness, PEqualNP.Outside.L_meta_143271.witness_fanInTwo, by decide, ?_⟩
  decide +kernel
