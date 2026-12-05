import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147490

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [7, 10]⟩
  ], 11⟩

theorem witness_fanInTwo : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_147490

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147490 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (78370268268359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147490.witness, PEqualNP.Outside.L_meta_147490.witness_fanInTwo, by decide, ?_⟩
  decide +kernel
