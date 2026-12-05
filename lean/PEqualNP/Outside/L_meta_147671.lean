import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147671

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [2, 8]⟩
  ], 9⟩

theorem witness_fanInTwo : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_147671

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147671 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641479790981360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_147671.witness, PEqualNP.Outside.L_meta_147671.witness_fanInTwo, by decide, ?_⟩
  decide +kernel
