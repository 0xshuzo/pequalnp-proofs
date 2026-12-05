import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155708_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [7, 5]⟩,
    ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.or, [9, 1]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_155708_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155708 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221764974778445550 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_155708_aux.witness, PEqualNP.Outside.L_meta_155708_aux.h_fan, by decide +kernel, by decide +kernel⟩
