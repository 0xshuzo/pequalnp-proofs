import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151515_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.and, [7, 2]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.and, [1, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_151515_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151515 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (35980 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_151515_aux.witness, PEqualNP.Outside.L_meta_151515_aux.h_fan, by decide +kernel, by decide +kernel⟩
