import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147893_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [4, 1]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.or, [8, 7]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147893_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147893 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12948974827316969471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147893_aux.witness, PEqualNP.Outside.L_meta_147893_aux.h_fan, by decide +kernel, by decide +kernel⟩
