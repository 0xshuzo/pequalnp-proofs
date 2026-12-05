import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153979_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [11, 7]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153979_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153979 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214294589647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_153979_aux.witness, PEqualNP.Outside.L_meta_153979_aux.h_fan, by decide +kernel, by decide +kernel⟩
