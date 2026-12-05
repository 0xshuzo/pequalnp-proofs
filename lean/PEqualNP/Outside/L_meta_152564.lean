import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152564_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [6, 6]⟩,
    ⟨GateOp.and, [8, 4]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [10, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_152564_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152564 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603016623445 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_152564_aux.witness, PEqualNP.Outside.L_meta_152564_aux.h_fan, by decide +kernel, by decide +kernel⟩
