import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166596_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [6, 3]⟩,
    ⟨GateOp.or, [6, 0]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.and, [9, 8]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.or, [1, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166596_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166596 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987159433075477759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166596_aux.witness, PEqualNP.Outside.L_meta_166596_aux.h_fan, by decide +kernel, by decide +kernel⟩
