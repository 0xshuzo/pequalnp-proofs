import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142376

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [6, 8]⟩
  ], 9⟩

theorem witness_fanInTwo : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_142376

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142376 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17678305659165431125 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142376.witness, PEqualNP.Outside.L_meta_142376.witness_fanInTwo, by decide, ?_⟩
  decide +kernel
