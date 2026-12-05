import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149476_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [4, 2]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [1, 9]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [11, 8]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149476_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149476 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432969185875136463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_149476_aux.witness, PEqualNP.Outside.L_meta_149476_aux.h_fan, by decide +kernel, by decide +kernel⟩
