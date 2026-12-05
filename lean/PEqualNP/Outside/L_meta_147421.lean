import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147421_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.or, [4, 6]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.and, [9, 8]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147421_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147421 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14276471295228 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147421_aux.witness, PEqualNP.Outside.L_meta_147421_aux.h_fan, by decide +kernel, by decide +kernel⟩
