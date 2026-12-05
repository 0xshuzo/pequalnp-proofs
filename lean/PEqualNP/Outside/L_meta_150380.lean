import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150380_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [7, 1]⟩,
    ⟨GateOp.and, [8, 5]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.and, [10, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150380_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150380 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723618074473400842 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_150380_aux.witness, PEqualNP.Outside.L_meta_150380_aux.h_fan, by decide +kernel, by decide +kernel⟩
