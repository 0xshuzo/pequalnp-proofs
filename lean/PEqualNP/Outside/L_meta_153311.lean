import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153311_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [6, 2]⟩,
    ⟨GateOp.and, [7, 3]⟩,
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.and, [10, 2]⟩,
    ⟨GateOp.or, [8, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153311_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_153311 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3458817291184042224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_153311_aux.witness, PEqualNP.Outside.L_meta_153311_aux.h_fan, by decide, by decide +kernel⟩
