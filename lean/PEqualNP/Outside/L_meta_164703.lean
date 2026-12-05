import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164703_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.and, [7, 1]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.and, [10, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_164703_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164703 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259542124548902016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_164703_aux.witness, PEqualNP.Outside.L_meta_164703_aux.h_fan, by decide +kernel, by decide +kernel⟩
