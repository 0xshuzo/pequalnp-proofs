import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145468

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [0, 7]⟩
  ], 8⟩

theorem witness_fanInTwo : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_145468

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145468 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743707205675690 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145468.witness, PEqualNP.Outside.L_meta_145468.witness_fanInTwo, by decide, ?_⟩
  decide +kernel
