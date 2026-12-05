import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153790_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.and, [8, 3]⟩,
    ⟨GateOp.and, [1, 8]⟩,
    ⟨GateOp.and, [9, 6]⟩,
    ⟨GateOp.or, [11, 10]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153790_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153790 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388630800300232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_153790_aux.witness, PEqualNP.Outside.L_meta_153790_aux.h_fan, by decide +kernel, by decide +kernel⟩
