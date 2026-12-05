import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168614_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.and, [7, 0]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [9, 3]⟩,
    ⟨GateOp.or, [6, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168614_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168614 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6849833262249901839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168614_aux.witness, PEqualNP.Outside.L_meta_168614_aux.h_fan, by decide +kernel, by decide +kernel⟩
