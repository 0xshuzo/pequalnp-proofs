import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146396

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [9, 10]⟩
  ], 11⟩

theorem witness_fanInTwo : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_146396

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146396 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777192819753215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146396.witness, PEqualNP.Outside.L_meta_146396.witness_fanInTwo, by decide, ?_⟩
  decide +kernel
