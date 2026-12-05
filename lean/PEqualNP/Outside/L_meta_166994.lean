import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166994_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.or, [2, 9]⟩,
    ⟨GateOp.and, [10, 4]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166994_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166994 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17506054705584799744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166994_aux.witness, PEqualNP.Outside.L_meta_166994_aux.h_fan, by decide +kernel, by decide +kernel⟩
