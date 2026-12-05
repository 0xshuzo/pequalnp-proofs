import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157459_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [7, 2]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [8, 1]⟩,
    ⟨GateOp.and, [10, 9]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_157459_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157459 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12583116 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_157459_aux.witness, PEqualNP.Outside.L_meta_157459_aux.h_fan, by decide +kernel, by decide +kernel⟩
