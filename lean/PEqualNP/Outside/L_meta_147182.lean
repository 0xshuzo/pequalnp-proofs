import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147182

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [10, 2]⟩
  ], 11⟩

theorem witness_fanInTwo : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_147182

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147182 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445883091679510512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147182.witness, PEqualNP.Outside.L_meta_147182.witness_fanInTwo, by decide, ?_⟩
  decide +kernel
