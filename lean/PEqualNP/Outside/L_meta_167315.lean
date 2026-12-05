import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167315_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.and, [7, 1]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [9, 7]⟩,
    ⟨GateOp.and, [8, 2]⟩,
    ⟨GateOp.and, [6, 10]⟩,
    ⟨GateOp.or, [11, 12]⟩
  ], 13⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_167315_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_167315 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889313454415708330 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_167315_aux.witness, PEqualNP.Outside.L_meta_167315_aux.h_fan, by decide +kernel, by decide +kernel⟩
