import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155868_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [4, 5]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.and, [0, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_155868_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155868 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12252792656043747840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_155868_aux.witness, PEqualNP.Outside.L_meta_155868_aux.h_fan, by decide +kernel, by decide +kernel⟩
