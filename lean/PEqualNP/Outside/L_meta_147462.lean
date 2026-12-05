import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147462

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [7, 9]⟩
  ], 10⟩

theorem witness_fanInTwo : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_147462

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147462 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1431590228 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147462.witness, PEqualNP.Outside.L_meta_147462.witness_fanInTwo, by decide, ?_⟩
  decide +kernel
