import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147240_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 1]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.and, [7, 0]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [10, 9]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147240_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147240 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (224300372127402 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147240_aux.witness, PEqualNP.Outside.L_meta_147240_aux.h_fan, by decide +kernel, by decide +kernel⟩
