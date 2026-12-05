import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156567_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 1]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.or, [11, 2]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156567_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156567 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723905338232534527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156567_aux.witness, PEqualNP.Outside.L_meta_156567_aux.h_fan, by decide +kernel, by decide +kernel⟩
