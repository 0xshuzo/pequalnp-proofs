import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146787

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [5, 9]⟩
  ], 10⟩

theorem witness_fanInTwo : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_146787

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146787 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297900023231807488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146787.witness, PEqualNP.Outside.L_meta_146787.witness_fanInTwo, by decide, ?_⟩
  decide +kernel
