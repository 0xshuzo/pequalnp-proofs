import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147888_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [8, 1]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147888_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147888 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771750702111776255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147888_aux.witness, PEqualNP.Outside.L_meta_147888_aux.h_fan, by decide +kernel, by decide +kernel⟩
