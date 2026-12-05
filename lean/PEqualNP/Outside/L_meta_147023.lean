import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147023

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [1, 8]⟩
  ], 9⟩

theorem witness_fanInTwo : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_147023

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147023 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14449799407782592512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147023.witness, PEqualNP.Outside.L_meta_147023.witness_fanInTwo, by decide, ?_⟩
  decide +kernel
