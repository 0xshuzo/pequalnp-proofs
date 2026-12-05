import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168741_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [3, 9]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [11, 10]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168741_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168741 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348801861464944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168741_aux.witness, PEqualNP.Outside.L_meta_168741_aux.h_fan, by decide +kernel, by decide +kernel⟩
