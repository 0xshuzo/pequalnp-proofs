import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146708

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [5, 9]⟩
  ], 10⟩

theorem witness_fanInTwo : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_146708

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146708 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414633472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146708.witness, PEqualNP.Outside.L_meta_146708.witness_fanInTwo, by decide, ?_⟩
  decide +kernel
