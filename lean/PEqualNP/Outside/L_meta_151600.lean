import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151600_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [8, 2]⟩,
    ⟨GateOp.and, [9, 0]⟩,
    ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.or, [10, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_151600_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151600 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527612247705893800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_151600_aux.witness, PEqualNP.Outside.L_meta_151600_aux.h_fan, by decide +kernel, by decide +kernel⟩
