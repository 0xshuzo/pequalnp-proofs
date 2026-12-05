import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146323

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [5, 9]⟩
  ], 10⟩

theorem witness_fanInTwo : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_146323

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146323 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446732344153866240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_146323.witness, PEqualNP.Outside.L_meta_146323.witness_fanInTwo, by decide, ?_⟩
  decide +kernel
