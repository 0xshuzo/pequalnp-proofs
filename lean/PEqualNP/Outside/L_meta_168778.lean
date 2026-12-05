import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168778_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 0]⟩,
    ⟨GateOp.and, [3, 0]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.or, [2, 6]⟩,
    ⟨GateOp.and, [9, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168778_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168778 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940362862484520960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168778_aux.witness, PEqualNP.Outside.L_meta_168778_aux.h_fan, by decide +kernel, by decide +kernel⟩
