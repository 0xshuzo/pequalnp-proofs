import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149059_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 5]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [8, 0]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.and, [8, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149059_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149059 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295014591171198720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_149059_aux.witness, PEqualNP.Outside.L_meta_149059_aux.h_fan, by decide +kernel, by decide +kernel⟩
