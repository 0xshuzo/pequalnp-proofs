import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158641_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.and, [7, 4]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.and, [9, 2]⟩,
    ⟨GateOp.not, [10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158641_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158641 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1143650418532749311 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_158641_aux.witness, PEqualNP.Outside.L_meta_158641_aux.h_fan, by decide +kernel, by decide +kernel⟩
