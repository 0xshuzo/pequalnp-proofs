import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164944_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.and, [7, 4]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [8, 4]⟩,
    ⟨GateOp.and, [11, 10]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_164944_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164944 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (230621829540304213 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_164944_aux.witness, PEqualNP.Outside.L_meta_164944_aux.h_fan, by decide +kernel, by decide +kernel⟩
