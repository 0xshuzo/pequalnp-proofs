import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147474

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 10]⟩
  ], 11⟩

theorem witness_fanInTwo : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_147474

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147474 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746770297542410239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147474.witness, PEqualNP.Outside.L_meta_147474.witness_fanInTwo, by decide, ?_⟩
  decide +kernel
