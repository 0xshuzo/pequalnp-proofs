import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147612_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.and, [7, 8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147612_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147612 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16711884 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147612_aux.witness, PEqualNP.Outside.L_meta_147612_aux.h_fan, by decide +kernel, by decide +kernel⟩
