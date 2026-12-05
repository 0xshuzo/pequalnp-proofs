import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142650

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [5, 7]⟩
  ], 8⟩

theorem witness_fanInTwo : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_142650

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142650 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738550381608960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142650.witness, PEqualNP.Outside.L_meta_142650.witness_fanInTwo, by decide, ?_⟩
  decide +kernel
