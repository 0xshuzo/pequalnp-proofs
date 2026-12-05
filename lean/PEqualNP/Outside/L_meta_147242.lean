import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147242_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [4, 5]⟩,
    ⟨GateOp.and, [6, 1]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [11, 9]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147242_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147242 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15982242637545493760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147242_aux.witness, PEqualNP.Outside.L_meta_147242_aux.h_fan, by decide +kernel, by decide +kernel⟩
