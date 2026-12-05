import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168046_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.and, [2, 0]⟩,
    ⟨GateOp.or, [4, 6]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.and, [10, 1]⟩,
    ⟨GateOp.and, [11, 9]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168046_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168046 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57421445018157260 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168046_aux.witness, PEqualNP.Outside.L_meta_168046_aux.h_fan, by decide +kernel, by decide +kernel⟩
