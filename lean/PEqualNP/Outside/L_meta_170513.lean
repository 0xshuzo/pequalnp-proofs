import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170513_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.or, [9, 2]⟩,
    ⟨GateOp.and, [10, 6]⟩,
    ⟨GateOp.and, [8, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170513_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_170513 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062513825508290720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_170513_aux.witness, PEqualNP.Outside.L_meta_170513_aux.h_fan, by decide +kernel, by decide +kernel⟩
