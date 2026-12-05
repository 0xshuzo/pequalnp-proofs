import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160531_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 1]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [7, 3]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.or, [9, 0]⟩,
    ⟨GateOp.and, [12, 11]⟩
  ], 13⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_160531_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_160531 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57608834427955882 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_160531_aux.witness, PEqualNP.Outside.L_meta_160531_aux.h_fan, by decide +kernel, by decide +kernel⟩
