import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152601_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 3]⟩,
    ⟨GateOp.or, [4, 6]⟩,
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.and, [5, 2]⟩,
    ⟨GateOp.and, [9, 8]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [11, 0]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_152601_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152601 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829202084407808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_152601_aux.witness, PEqualNP.Outside.L_meta_152601_aux.h_fan, by decide +kernel, by decide +kernel⟩
