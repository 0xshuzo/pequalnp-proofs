import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168407_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 2]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.and, [2, 0]⟩,
    ⟨GateOp.or, [4, 7]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [5, 10]⟩,
    ⟨GateOp.or, [9, 3]⟩,
    ⟨GateOp.and, [12, 11]⟩
  ], 13⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168407_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168407 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872316405132296192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168407_aux.witness, PEqualNP.Outside.L_meta_168407_aux.h_fan, by decide +kernel, by decide +kernel⟩
