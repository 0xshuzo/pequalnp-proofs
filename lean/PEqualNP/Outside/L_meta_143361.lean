import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143361_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.and, [6, 5]⟩,
    ⟨GateOp.or, [7, 2]⟩,
    ⟨GateOp.not, [8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143361_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_143361 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4238682002231055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_143361_aux.witness, PEqualNP.Outside.L_meta_143361_aux.h_fan, by decide, by decide +kernel⟩
