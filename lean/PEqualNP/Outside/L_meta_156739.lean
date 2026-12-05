import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156739_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [2, 5]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.and, [6, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156739_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156739 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67273545947742463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156739_aux.witness, PEqualNP.Outside.L_meta_156739_aux.h_fan, by decide +kernel, by decide +kernel⟩
