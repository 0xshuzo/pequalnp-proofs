import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147416

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [0, 9]⟩
  ], 10⟩

theorem witness_fanInTwo : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_147416

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147416 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153140206377806506 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147416.witness, PEqualNP.Outside.L_meta_147416.witness_fanInTwo, by decide, ?_⟩
  decide +kernel
