import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156953_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.or, [10, 2]⟩,
    ⟨GateOp.or, [9, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156953_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156953 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073625661695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156953_aux.witness, PEqualNP.Outside.L_meta_156953_aux.h_fan, by decide +kernel, by decide +kernel⟩
