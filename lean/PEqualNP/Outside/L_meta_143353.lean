import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143353_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [6, 4]⟩,
    ⟨GateOp.or, [7, 0]⟩,
    ⟨GateOp.and, [8, 3]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143353_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_143353 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12610265876550167040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_143353_aux.witness, PEqualNP.Outside.L_meta_143353_aux.h_fan, by decide, by decide +kernel⟩
