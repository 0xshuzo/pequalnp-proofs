import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146635_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [0, 0]⟩,
    ⟨GateOp.and, [7, 5]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.and, [10, 6]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_146635_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146635 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872316422295453440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_146635_aux.witness, PEqualNP.Outside.L_meta_146635_aux.h_fan, by decide +kernel, by decide +kernel⟩
