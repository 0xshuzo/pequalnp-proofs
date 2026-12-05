import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147634_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 0]⟩,
    ⟨GateOp.and, [6, 4]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.not, [8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147634_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147634 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1600126975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147634_aux.witness, PEqualNP.Outside.L_meta_147634_aux.h_fan, by decide +kernel, by decide +kernel⟩
