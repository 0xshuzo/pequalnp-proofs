import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150853_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.and, [3, 1]⟩,
    ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [9, 10]⟩,
    ⟨GateOp.and, [2, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150853_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150853 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (124176094490864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_150853_aux.witness, PEqualNP.Outside.L_meta_150853_aux.h_fan, by decide +kernel, by decide +kernel⟩
